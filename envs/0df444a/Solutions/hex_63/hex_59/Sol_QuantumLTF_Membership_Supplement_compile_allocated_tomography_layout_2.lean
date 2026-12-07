-- Prove2me | solution 2 for QuantumLTF.Membership.Supplement.compile_allocated_tomography_layout
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T12:11:02.541938+00:00
-- url     : https://prove2.me/submissions/67ba63cb-be0f-4f56-b925-753ce0f8779d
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

import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_7b.hex_4c.Thm_section5_reversible_circuit_permutation
import Theorems.hex_a4.hex_a8.Thm_QuantumLTF_Membership_Supplement_compile_allocated_pre_orientation_canonical
import Theorems.hex_48.hex_50.Thm_QuantumLTF_Membership_Supplement_circuit_place_on_wires
import Theorems.hex_18.hex_a0.Thm_QuantumLTF_Membership_Supplement_probMixed_embedOp_coordinate_trace

open Matrix QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
open Section5OrientationLayout Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem reversible_unitary {n : ℕ} (C : Circuit gatesRev n) :
    C.unitary ∈ Matrix.unitaryGroup (Qubits n) ℂ := by
  classical
  obtain ⟨f,hf⟩ := section5_reversible_circuit_permutation C
  have he (z y : Qubits n) : C.unitary y z = if f z = y then 1 else 0 := by
    have hh := congrFun (congrArg WithLp.ofLp (hf z)) y
    change (∑ j : Qubits n, C.unitary y j * (ket z : EuclideanSpace ℂ (Qubits n)) j) =
      (ket (f z) : EuclideanSpace ℂ (Qubits n)) y at hh
    rw [Finset.sum_eq_single z] at hh
    · by_cases h : f z = y
      · subst y
        simpa [ket, PiLp.single_apply] using hh
      · simpa [ket, PiLp.single_apply, h, Ne.symm h] using hh
    · intro j _ hj
      simp [ket, PiLp.single_apply, hj, Ne.symm hj]
    · exact fun hz => (hz (Finset.mem_univ _)).elim
  rw [Matrix.mem_unitaryGroup_iff]
  funext i j
  rw [Matrix.mul_apply]
  rw [← Equiv.sum_comp f.symm (fun z => C.unitary i z * (star C.unitary) z j)]
  simp only [Matrix.star_apply, he, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single i]
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · intro l _ hl
    simp [hl]
  · exact fun hi => (hi (Finset.mem_univ _)).elim

private theorem probMixed_comp {ι : Type} [Fintype ι] [DecidableEq ι]
    (V W ρ : Matrix ι ι ℂ) (E : ι → Prop) [DecidablePred E] :
    probMixed (V*W) ρ E = probMixed V (W*ρ*W.conjTranspose) E := by
  simp only [probMixed, Matrix.conjTranspose_mul, mul_assoc]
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
          (u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℂ (Qubits b)),
          Uncontrolled cq ∧ ForwardOnly cq ∧ cq.queryCount 0 ≤ 3 ∧
          (cq.gateCount : ℝ) ≤ C' * (n / ε ^ 2) * (1 + Real.log (1 / ε)) * Real.log n ^ K' ∧
          ∀ oc : Circuit gatesRev (width n q a),
          oc.size ≤ (128*(n+a+34)^4+1)*3+3+19*(a+2)*n →
            ∃ (pp : Circuit gatesRev (K*s+e)) (ℓo fo : ℕ) (ov : Fin n → Fin ℓo ↪ Fin (K*s+e)),
            (pp.size : ℝ) ≤ C' * (n / ε) ^ K' ∧
            ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
            ∀ U : Matrix (Qubits (n * q + 1)) (Qubits (n * q + 1)) ℂ, IsQEX (q := q) w U →
              ‖u w‖ = 1 ∧ (∀ i, u w (ι i) = (w i : ℂ)) ∧ 11/12 ≤ P.success (u w) (ε^2/1152) ∧
              (pp.unitary * cq.unitary (fun _ => U)) ∈ Matrix.unitaryGroup (Qubits (K*s+e)) ℂ ∧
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
                ∀ E : EuclideanSpace ℝ (Fin n) → Prop,
                  probMixed (pp.unitary * cq.unitary (fun _ => U)) (padDensity e (dirTensorPow s K w))
                    (fun z => E (WithLp.toLp 2 fun i => readFp (ov i) fo z)) =
                  probMixed oc.unitary (section5_mixed_qex_density (split n q a) σ w)
                    (fun z => E (readout P.fractionalBits z)) := by
  classical
  obtain ⟨C',hC',K',hprep⟩ := compile_allocated_pre_orientation_canonical C hC k
  refine ⟨C',hC',K',?_⟩
  intro n hn ε hε hε' K q s hs hgrid m P b τ hm hP hcopies hseed hgate hselect hpost hwidth hsuccess
  obtain ⟨e,cq,a,ι,u,place,pp₀,hunc,hfwd,hquery,hquant,hbudget,hpre⟩ :=
    hprep n hn ε hε hε' K q s hs hgrid m P hm hP hcopies hseed hgate hselect hpost hwidth hsuccess
  refine ⟨e,cq,a,ι,u,hunc,hfwd,hquery,hquant,?_⟩
  intro oc hoc
  let oc' : Circuit gatesRev (K*s+e) := oc.map (fun g => ⟨g.gate,g.mem,g.wires.trans place⟩)
  obtain ⟨hosize,homat⟩ := circuit_place_on_wires place oc
  change oc'.size = oc.size at hosize
  change oc'.unitary = embedOp oc.unitary place at homat
  let pp := pp₀ ++ oc'
  let ov (i : Fin n) := (section5_msb_register (output (q:=q) (a:=a) i)).trans place
  refine ⟨pp,a+2,P.fractionalBits,ov,?_,?_⟩
  · have hspp : pp.size = pp₀.size + oc'.size := by simp [pp, Circuit.size]
    rw [hspp, Nat.cast_add, hosize]
    have hco : (oc.size : ℝ) ≤ ((128*(n+a+34)^4+1)*3+3+19*(a+2)*n : ℕ) := by
      exact_mod_cast hoc
    exact (add_le_add (le_refl (pp₀.size : ℝ)) hco).trans hbudget
  · intro w hw U hU
    let V := pp₀.unitary * cq.unitary (fun _ => U)
    let ρ := padDensity e (dirTensorPow s K w)
    have hcomp : pp.unitary * cq.unitary (fun _ => U) = oc'.unitary * V := by
      rw [show pp = pp₀ ++ oc' from rfl, circuit_unitary_append, mul_assoc]
    obtain ⟨huw,hiw,hsuc,hV,x,σ,hx,hσ,hpartial⟩ := hpre w hw U hU
    refine ⟨huw,hiw,hsuc,?_,x,σ,hx,hσ,?_⟩
    · rw [hcomp]
      exact (Matrix.unitaryGroup (Qubits (K*s+e)) ℂ).mul_mem (reversible_unitary oc') hV
    · intro E
      let F : Qubits (width n q a) → Prop := fun z => E (readout P.fractionalBits z)
      let Ω := V * ρ * V.conjTranspose
      change probMixed (pp.unitary * cq.unitary (fun _ => U)) ρ (fun z => F (z ∘ place)) =
        probMixed oc.unitary (section5_mixed_qex_density (split n q a) σ w) F
      rw [hcomp, probMixed_comp, homat]
      obtain ⟨ev,hev,houtside,hevent⟩ := probMixed_embedOp_coordinate_trace place oc.unitary Ω F
      have hrel :
          (fun i j => ∑ g : {l : Fin (K*s+e) // l ∉ Set.range place} → Bool,
            Ω (ev.symm (g,i)) (ev.symm (g,j))) =
              section5_mixed_qex_density (split n q a) σ w := by
        funext i j
        exact hpartial ev hev houtside i j
      rw [hrel] at hevent
      exact hevent
