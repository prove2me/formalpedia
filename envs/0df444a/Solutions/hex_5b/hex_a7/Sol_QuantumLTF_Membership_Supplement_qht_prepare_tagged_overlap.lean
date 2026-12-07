-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_prepare_tagged_overlap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T19:35:27.557327+00:00
-- url     : https://prove2.me/submissions/ad0ef578-b365-4673-aef4-5ce738d8538d
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex
import Definitions.hex_97.hex_23.Def_QuantumLTF_Membership_Supplement_ForwardOnly
import Definitions.hex_94.hex_db.Def_QuantumLTF_Membership_Supplement_projDist

import Definitions.hex_b9.hex_72.Def_Section5Verified_Section5DiscretizationLemma


import Definitions.hex_62.hex_f1.Def_QuantumLTF_Example_HermiteModel
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_85.hex_4f.Thm_QuantumLTF_Membership_Supplement_qht_scalar_sample_norm_error
import Theorems.hex_1e.hex_29.Thm_QuantumLTF_Membership_Supplement_qht_prepare_tagged_normalized

open QAlgorithms QuantumLTF.Membership QuantumLTF.Example QuantumLTF.Membership.Supplement
open Classical Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

private def appendSplit (N a : ℕ) : Qubits (N+a) ≃ Qubits N × Qubits a where
  toFun z := (z ∘ Fin.castAddEmb a, fun j => z (Fin.natAdd N j))
  invFun u := Fin.append u.1 u.2
  left_inv z := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv u := by
    apply Prod.ext
    · funext j
      exact Fin.append_left _ _ _
    · funext j
      exact Fin.append_right _ _ _

private theorem tagged_norm_sq (q a k : ℕ) (u : EuclideanSpace ℂ (Qubits q)) :
    let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
      if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
        u (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
    ‖tagged‖^2 = ‖u‖^2 := by
  classical
  intro tagged
  let z₀ : Qubits a := fun _ => false
  let e := (appendSplit q (q+a)).trans
    (Equiv.prodCongr (Equiv.refl (Qubits q)) (appendSplit q a))
  have entry (r x : Qubits q) (y : Qubits a) :
      ‖tagged (e.symm (r,x,y))‖^2 =
        if r = natToBits q k then (if y = z₀ then ‖u x‖^2 else 0) else 0 := by
    change ‖(if Fin.append r (Fin.append x y) ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
        (∀ j : Fin a, Fin.append r (Fin.append x y) (Fin.natAdd q (Fin.natAdd q j)) = false)
          then u (fun j => Fin.append r (Fin.append x y) (Fin.natAdd q (j.castAdd a))) else 0)‖^2 = _
    have hr : Fin.append r (Fin.append x y) ∘ Fin.castAddEmb (q+a) = r := by
      funext j
      exact Fin.append_left _ _ _
    rw [hr]
    simp only [Fin.append_right, Fin.append_left]
    have hy : (∀ j : Fin a, y j = false) ↔ y = z₀ :=
      ⟨fun h => funext h, fun h j => congrFun h j⟩
    by_cases hr : r = natToBits q k <;> by_cases hy' : y = z₀ <;>
      simp [hr,hy',hy,z₀]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    ← Equiv.sum_comp e.symm (fun i => ‖tagged i‖^2), Fintype.sum_prod_type]
  change (∑ r : Qubits q, ∑ xy : Qubits q × Qubits a, ‖tagged (e.symm (r,xy))‖^2) = _
  simp_rw [Fintype.sum_prod_type, entry]
  rw [Finset.sum_eq_single (natToBits q k)]
  · simp
  · intro r _ hr
    simp [hr]
  · simp

theorem solution :
    ∃ Cg Cs : ℝ, 0 < Cg ∧ 0 < Cs ∧
      ∀ D q : ℕ, 2 ≤ D → D ≤ 2^q →
      ∀ δ : ℝ, 0 < δ → δ < 1/2 → Real.log (1/δ) < D →
        Cg*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q →
        ∃ a₀ : ℕ, ∀ a : ℕ, a₀ ≤ a → ∃ P : Circuit gates12 (q+(q+a)),
          (P.size : ℝ) ≤ Cs*Real.log ((2:ℝ)^q)^3*Real.log (1/δ) ∧
          ∀ k : Fin D,
            let input := 
              ket (Fin.append (natToBits q k) (fun _ : Fin (q+a) => false))
            let tagged := (WithLp.toLp 2 fun z : Qubits (q+(q+a)) =>
              if z ∘ Fin.castAddEmb (q+a) = natToBits q k ∧
                (∀ j : Fin a, z (Fin.natAdd q (Fin.natAdd q j)) = false) then
                discreteHermiteKet q k (fun j => z (Fin.natAdd q (j.castAdd a))) else 0)
            1 - δ^2/16 ≤ (inner ℂ tagged (act P.unitary input)).re ∧
            ∀ z : Qubits (q+(q+a)), z ∘ Fin.castAddEmb (q+a) ≠ natToBits q k →
              act P.unitary input z = 0 := by
  obtain ⟨Cg,Cs,hCg,hCs,hprep⟩ := qht_prepare_tagged_normalized
  let B : ℝ := 64*Real.pi+16/Real.pi
  let G := max Cg (64*B)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨G,Cs,hCg.trans_le (le_max_left _ _),hCs,?_⟩
  intro D q hD hDq δ hδ hδ' hlog hgrid
  have grid {K : ℝ} (hK : K ≤ G) :
      K*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) ≤ (2:ℝ)^q :=
    le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (by positivity) _))
      (Real.rpow_nonneg (by positivity) _)) hgrid
  obtain ⟨a₀,ha₀⟩ := hprep D q hD hDq δ hδ hδ' hlog (grid (le_max_left _ _))
  refine ⟨a₀,?_⟩
  intro a ha
  obtain ⟨P,hP,hcorrect⟩ := ha₀ a ha
  refine ⟨P,hP,?_⟩
  intro k input tagged
  obtain ⟨⟨v,hv,ht,hclose⟩,hsupport⟩ := hcorrect k
  refine ⟨?_,hsupport⟩
  let ψ := act P.unitary input
  have hin : ‖input‖ = 1 := by
    let r := Fin.append (natToBits q k) (fun _ : Fin (q+a) => false)
    change ‖ket r‖ = 1
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1),
      EuclideanSpace.norm_sq_eq, Finset.sum_eq_single r]
    · simp [ket, PiLp.single_apply]
    · intro z _ hz
      simp [ket, PiLp.single_apply, hz, Ne.symm hz]
    · simp
  have hp : ‖ψ‖ = 1 := by
    change ‖act P.unitary input‖ = 1
    rw [act_norm_of_mem_unitaryGroup (circuit_unitary_mem_unitaryGroup P), hin]
  have hq : 0 < q := by
    by_contra! h
    have hzero : q = 0 := by omega
    simp [hzero] at hDq
    omega
  have hD1 : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have hDp : (D:ℝ) ≤ (D:ℝ)^(9/4:ℝ) := by
    nth_rw 1 [← Real.rpow_one (D:ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hD1 (by norm_num)
  have hδbase : 1 ≤ 1/δ := (le_div_iff₀ hδ).2 (by linarith)
  have hδpow : (δ^2)⁻¹ ≤ (1/δ)^(13/4:ℝ) := by
    rw [← inv_pow, ← one_div, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hδbase (by norm_num)
  have hk : (k.val:ℝ)+2 ≤ 2*(D:ℝ) := by
    have h : (k.val:ℝ)+1 ≤ (D:ℝ) := by exact_mod_cast (show k.val+1 ≤ D by omega)
    linarith
  have hM : 0 < (2:ℝ)^q := by positivity
  have hBM : 64*B*(D:ℝ)*(δ^2)⁻¹ ≤ (2:ℝ)^q := by
    calc
      _ ≤ 64*B*(D:ℝ)^(9/4:ℝ)*(1/δ)^(13/4:ℝ) := by gcongr
      _ ≤ _ := grid (le_max_right _ _)
  have herr : B*((k.val:ℝ)+2)/(2:ℝ)^q ≤ δ^2/32 := by
    apply (div_le_iff₀ hM).2
    have hn : δ^2 ≠ 0 := by positivity
    have he := mul_le_mul_of_nonneg_right hBM (show 0 ≤ δ^2 by positivity)
    rw [mul_assoc, inv_mul_cancel₀ hn, mul_one] at he
    linarith [mul_le_mul_of_nonneg_left hk hB.le]
  have hquad : |‖tagged‖^2 - 1| ≤ δ^2/32 := by
    rw [show ‖tagged‖^2 = ‖discreteHermiteKet q k‖^2 from tagged_norm_sq q a k _]
    exact (qht_scalar_sample_norm_error q k hq).trans herr
  have hn : 1-δ^2/32 ≤ ‖tagged‖ := by
    have hlo := (abs_le.mp hquad).1
    by_cases h : 1 ≤ ‖tagged‖
    · nlinarith
    · have h' := mul_le_mul_of_nonneg_left (le_of_not_ge h) (norm_nonneg tagged)
      nlinarith only [h',hlo]
  have hi : 1-δ^2/128 ≤ (inner ℂ v ψ).re := by
    have hs := @norm_sub_sq ℂ _ _ _ _ v ψ
    rw [hv,hp] at hs
    change ‖v-ψ‖^2 = 1^2 - 2*(inner ℂ v ψ).re+1^2 at hs
    have hcl : ‖v-ψ‖ ≤ δ/8 := by rw [norm_sub_rev]; exact hclose
    have hb := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ δ/8 by positivity)).2 hcl
    linarith only [hs,hb]
  have hnt : 0 ≤ 1-δ^2/32 := by nlinarith [mul_self_lt_mul_self hδ.le hδ']
  have hit : 0 ≤ 1-δ^2/128 := by nlinarith [mul_self_lt_mul_self hδ.le hδ']
  have hreal : (inner ℂ tagged ψ).re = ‖tagged‖*(inner ℂ v ψ).re := by
    change tagged = (‖tagged‖ : ℂ) • v at ht
    calc
      _ = (inner ℂ ((‖tagged‖ : ℂ) • v) ψ).re :=
        congrArg (fun u => (inner ℂ u ψ).re) ht
      _ = _ := by rw [inner_smul_left]; simp
  change 1-δ^2/16 ≤ (inner ℂ tagged ψ).re
  rw [hreal]
  calc
    _ ≤ (1-δ^2/32)*(1-δ^2/128) := by nlinarith [sq_nonneg δ,sq_nonneg (δ^2)]
    _ ≤ _ := mul_le_mul hn hi hit (norm_nonneg tagged)
