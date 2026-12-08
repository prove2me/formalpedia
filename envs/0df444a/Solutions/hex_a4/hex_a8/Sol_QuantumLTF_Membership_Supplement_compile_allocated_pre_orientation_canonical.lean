-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.compile_allocated_pre_orientation_canonical
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-08T18:59:40.800747+00:00
-- url     : https://prove2.me/submissions/9645414a-8563-43dc-b3c9-d796914e9ea8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_6f.hex_de.Def_QuantumLTF_Membership_readFp
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_b2.hex_b3.Def_QuantumLTF_Membership_Supplement_IsStateOnSpan
import Definitions.hex_83.hex_19.Def_QuantumLTF_Membership_Supplement_dirTensorPow
import Definitions.hex_e2.hex_b0.Def_QuantumLTF_Membership_Supplement_padDensity
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed

import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

import Definitions.hex_a0.hex_b3.Def_Section5Verified_Section5OrientationAmplification
import Definitions.hex_10.hex_19.Def_Section5Verified_Section5OrientationDecision
import Definitions.hex_79.hex_81.Def_Section5Verified_Section5OrientationLayout
import Definitions.hex_f1.hex_a6.Def_Section5Verified_Section5MixedQEXMeasurement

import Theorems.hex_ee.hex_23.Thm_QuantumLTF_Membership_Supplement_compile_allocated_pre_orientation_blocks

open Matrix QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
open Section5OrientationLayout
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Classical in
private theorem weighted_fiber_sum {G T : Type} [Fintype G] [Fintype T] [DecidableEq T]
    (label : G → T) (weight : G → ℝ) (p : T → ℝ)
    (hp : ∀ t, (∑ g : G, if label g = t then weight g else 0) = p t)
    (v : T → ℂ) :
    (∑ g : G, (weight g:ℂ)*v (label g)) = ∑ t : T, (p t:ℂ)*v t := by
  classical
  let term (g : G) (t : T) : ℂ := (if label g = t then (weight g:ℂ) else 0) * v t
  have hf (g : G) : (∑ t : T, term g t) = (weight g:ℂ)*v (label g) := by
    rw [Finset.sum_eq_single (label g)]
    · simp [term]
    · intro t _ ht
      simp [term, Ne.symm ht]
    · simp
  have hs (t : T) :
      (∑ g : G, if label g = t then (weight g:ℂ) else 0) = (p t:ℂ) := by
    have H := congrArg (fun r : ℝ => (r:ℂ)) (hp t)
    push_cast at H
    calc
      _ = ∑ g : G, ((if label g = t then weight g else 0 : ℝ):ℂ) := by
        apply Finset.sum_congr rfl
        intro g _
        by_cases he : label g = t <;> simp [he]
      _ = _ := H
  calc
    _ = ∑ g : G, ∑ t : T, term g t := by simp_rw [hf]
    _ = ∑ t : T, ∑ g : G, term g t := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t _
      simp only [term, ← Finset.sum_mul, hs]

open Classical in
theorem solution
    (C : ℝ) (hC : 0 < C) (k : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ K' : ℕ,
      ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ K q s : ℕ, n ≤ 2^s → (2:ℝ)^40 * (n:ℝ)^2 ≤ (2:ℝ)^q →
      ∀ (m : ℕ) (P : HKOT23.PureTomography (Nat.clog 2 n) m),
        let b := Nat.clog 2 n
        let τ := ε^2/1152
        m ≤ K →
        P.HasSelectionSemantics →
        (m : ℝ) ≤ C*(2:ℝ)^b/τ →
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) →
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤ C*(b+1)^k*(1+Real.log (1/τ))) →
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤ C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) →
        (P.post.size : ℝ) ≤ C*((2:ℝ)^b/τ)^k →
        (P.width : ℝ)+(P.fractionalBits : ℝ) ≤ C*(1+Real.log ((2:ℝ)^b/τ))^k →
        (∀ u : EuclideanSpace ℂ (Qubits b), ‖u‖=1 → 11/12 ≤ P.success u τ) →
        ∃ (e : ℕ) (cq : OracleCircuit gates12 (fun _ : Fin 1 => n * q + 1) (K * s + e))
          (a : ℕ) (ι : Fin n ↪ Qubits b)
          (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Qubits b))
          (place : Fin (width n q a) ↪ Fin (K*s+e))
          (pp₀ : Circuit gatesRev (K*s+e)),
          Uncontrolled cq ∧ ForwardOnly cq ∧ cq.queryCount 0 ≤ 3 ∧
          (cq.gateCount : ℝ) ≤ C' * (n / ε ^ 2) * (1 + Real.log (1 / ε)) * Real.log n ^ K' ∧
          (pp₀.size : ℝ) + ((128*(n+a+34)^4+1)*3+3+19*(a+2)*n : ℕ) ≤ C' * (n / ε) ^ K' ∧
            ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
              ‖u w‖ = 1 ∧ (∀ i, u w (ι i) = (w i : ℂ)) ∧ 11/12 ≤ P.success (u w) (ε^2/1152) ∧
              (pp₀.unitary * cq.unitary (fun _ => U)) ∈ Matrix.unitaryGroup (Qubits (K*s+e)) ℂ ∧
              let T := Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace)
              let p : T → ℝ := fun t =>
                (Fintype.card (Qubits P.seedBits) : ℝ)⁻¹ *
                (∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ (u w).ofLp) (t.2.1 j))) *
                Complex.normSq (P.post.unitary t.2.2 (P.input t.1 t.2.1))
              ∃ (x : T → Fin n → Qubits (a+1))
                (σ : Matrix (DataWire n a → Bool) (DataWire n a → Bool) ℂ),
                (∀ t, estimateVector P.fractionalBits (x t) =
                  let r := (WithLp.toLp 2 fun i : Fin n => readFp (P.realWires (ι i)) P.fractionalBits t.2.2 :
                    EuclideanSpace ℝ (Fin n))
                  let im := (WithLp.toLp 2 fun i : Fin n => readFp (P.imagWires (ι i)) P.fractionalBits t.2.2 :
                    EuclideanSpace ℝ (Fin n))
                  if ‖im‖ ≤ ‖r‖ then r else im) ∧
                (∀ d, (σ d d).re = ∑ t, if d = estimateBits (x t) then p t else 0) ∧
                ∀ (eqv : Qubits (K*s+e) ≃
                      (({l : Fin (K*s+e) // l ∉ Set.range place} → Bool) × Qubits (width n q a))),
                  (∀ z, (eqv z).2 = z ∘ place) →
                  (∀ z i, (eqv z).1 i = z i.1) →
                  let V := pp₀.unitary * cq.unitary (fun _ => U)
                  let Ω := V * padDensity e (dirTensorPow s K w) * V.conjTranspose
                  ∀ i j, (∑ g : {l : Fin (K*s+e) // l ∉ Set.range place} → Bool,
                    Ω (eqv.symm (g,i)) (eqv.symm (g,j))) =
                    section5_mixed_qex_density (split n q a) σ w i j := by
  classical
  obtain ⟨C',hC',K',hblocks⟩ := compile_allocated_pre_orientation_blocks C hC k
  refine ⟨C',hC',K',?_⟩
  intro n hn ε hε hε' K q s hs hgrid m P b τ hm hP hcopies hseed hgate hselect hpost hwidth hsuccess
  obtain ⟨e,cq,a,ι,u,place,pp₀,hunc,hfwd,hquery,hquant,hbudget,hpre⟩ :=
    hblocks n hn ε hε hε' K q s hs hgrid m P hm hP hcopies hseed hgate hselect hpost hwidth hsuccess
  refine ⟨e,cq,a,ι,u,place,pp₀,hunc,hfwd,hquery,hquant,hbudget,?_⟩
  intro w hw U hU
  obtain ⟨hu,huv,hsuc,hV,x,label,weight,hx,hweight,hdensity⟩ := hpre w hw U hU
  let T := Qubits P.seedBits × (Fin m → Qubits b) × Qubits (P.seedBits+m*b+P.workspace)
  let p (t : T) : ℝ :=
    (Fintype.card (Qubits P.seedBits):ℝ)⁻¹ *
    (∏ j, Complex.normSq (((P.basisCircuit t.1 j).unitary *ᵥ (u w).ofLp) (t.2.1 j))) *
    Complex.normSq (P.post.unitary t.2.2 (P.input t.1 t.2.1))
  let A := DataWire n a → Bool
  let Pj (t : T) : Matrix A A ℂ :=
    fun d d' => if d = estimateBits (x t) ∧ d = d' then 1 else 0
  let σ : Matrix A A ℂ := fun d d' => ∑ t : T, (p t:ℂ) * Pj t d d'
  refine ⟨hu,huv,hsuc,hV,x,σ,hx,?_,?_⟩
  · intro d
    change (∑ t : T, (p t:ℂ)*Pj t d d).re =
      ∑ t : T, if d = estimateBits (x t) then p t else 0
    rw [← Complex.coe_reAddGroupHom, map_sum]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : d = estimateBits (x t) <;> simp [Pj,h]
  · intro ev hev houtside V Ω i j
    let G := {l : Fin (K*s+e) // l ∉ Set.range place} → Bool
    let D (t : T) := section5_mixed_qex_density (split n q a) (Pj t) w i j
    have hp (t : T) : (∑ g : G, if label g = t then weight g else 0) = p t :=
      hweight t
    calc
      _ = ∑ g : G, (weight g:ℂ) * D (label g) := by
        apply Finset.sum_congr rfl
        intro g _
        exact hdensity ev hev houtside g i j
      _ = ∑ t : T, (p t:ℂ)*D t := weighted_fiber_sum label weight p hp D
      _ = _ := by
        simp only [D, σ, section5_mixed_qex_density, Finset.sum_mul, mul_assoc]
