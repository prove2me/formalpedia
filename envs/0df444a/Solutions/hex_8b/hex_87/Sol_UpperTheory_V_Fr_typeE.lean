-- Prove2me | solution 1 for UpperTheory.V.Fr.typeE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:53:49.065587+00:00
-- url     : https://prove2.me/submissions/5eed4016-0575-4032-b552-2f86dea9b800

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_9b.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CoB
import Definitions.hex_70.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ArtinRees
import Definitions.hex_0f.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_AddMulSelfEqOfOrthogonalIdempotents
import Definitions.hex_1e.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_TwoDim
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_e9.hex_78.Thm_UpperTheory_V_Fr_co_B
import Theorems.hex_3f.hex_19.Thm_UpperTheory_V_Fr_cone_u
import Theorems.hex_77.hex_76.Thm_UpperTheory_V_Fr_idem
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
private theorem two_dim {K : Type} [Field K] (W : Submodule K (Fin 2 → K))
    (hE : ∀ v ∈ W, (![v 0, 0] : Fin 2 → K) ∈ W) (a b : Matrix (Fin 2) (Fin 2) K)
    (ha : ∀ v ∈ W, a *ᵥ v ∈ W) (hb : ∀ v ∈ W, b *ᵥ v ∈ W) (ha' : a 1 0 ≠ 0) (hb' : b 0 1 ≠ 0) :
    W = ⊥ ∨ W = ⊤ := by
  have h0 : ∀ v ∈ W, v 0 ≠ 0 → (![1, 0] : Fin 2 → K) ∈ W := fun v hv h => by
    convert W.smul_mem (v 0)⁻¹ (hE v hv) using 1
    ext i; fin_cases i <;> simp [h]
  have h1 : ∀ v ∈ W, v 1 ≠ 0 → (![0, 1] : Fin 2 → K) ∈ W := fun v hv h => by
    convert W.smul_mem (v 1)⁻¹ (W.sub_mem hv (hE v hv)) using 1
    ext i; fin_cases i <;> simp [h, vecHead, vecTail]
  have h01 : (![1, 0] : Fin 2 → K) ∈ W → (![0, 1] : Fin 2 → K) ∈ W := fun h =>
    h1 _ (ha _ h) (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using ha')
  have h10 : (![0, 1] : Fin 2 → K) ∈ W → (![1, 0] : Fin 2 → K) ∈ W := fun h =>
    h0 _ (hb _ h) (by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hb')
  rw [or_iff_not_imp_left]
  intro hW
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff W).1 hW
  have key : (![1, 0] : Fin 2 → K) ∈ W ∧ (![0, 1] : Fin 2 → K) ∈ W := by
    by_cases h : v 0 = 0
    · have h' : v 1 ≠ 0 := fun h' => hv0 (by ext i; fin_cases i <;> simp [h, h'])
      exact ⟨h10 (h1 v hv h'), h1 v hv h'⟩
    · exact ⟨h0 v hv h, h01 (h0 v hv h)⟩
  rw [eq_top_iff]
  intro x _
  convert W.add_mem (W.smul_mem (x 0) key.1) (W.smul_mem (x 1) key.2) using 1
  ext i; fin_cases i <;> simp
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ}, F.Ok C₀ → ∀ S : Space O F 3, ∀ (K : Type) [Field K] (f : S.A →+* K), S.u.TE (RingHom.ker f) → MatIrr ⊤ fun g : F.G0 => ((S.u.map f).r g).submatrix ![0, 2] ![0, 2] := by
  intro l _ O _ _ _ _ F C₀ hF S K _ f hT W hW
  obtain ⟨⟨hP, hM⟩, -, hee⟩ := hT
  obtain ⟨hco, -⟩ := co_B hF (Or.inr rfl) S
  have hid := idem hF (Or.inr rfl) S.B S.A S.u (cone_u hF (Or.inr rfl) S).2 0
  have hspan : ∀ M ∈ Submodule.span S.B (Set.range S.u.r), ∀ v ∈ W,
      ((M.map f).submatrix ![0, 2] ![0, 2]) *ᵥ v ∈ W := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      exact hW g (Subgroup.mem_top g)
    | zero =>
      intro v _
      rw [Matrix.map_zero _ (map_zero f), Matrix.submatrix_zero]
      simp
    | add x y _ _ hx hy =>
      intro v hv
      convert W.add_mem (hx v hv) (hy v hv) using 1
      rw [← Matrix.add_mulVec]
      congr 1
      ext i j
      exact map_add f _ _
    | smul c x _ hx =>
      intro v hv
      convert W.smul_mem (f (algebraMap S.B S.A c)) (hx v hv) using 1
      rw [← Matrix.smul_mulVec]
      congr 1
      ext i j
      exact map_mul f (algebraMap S.B S.A c) _
  have hodd : ∀ g i j, Odd (w 3 i - w 3 j) → f (S.u.r g i j) = 0 := fun g i j h =>
    hee (Ideal.subset_span ⟨g, i, j, h, rfl⟩)
  obtain ⟨g, hg⟩ : ∃ g, f (S.u.r g 2 0) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hP (Ideal.span_le.2 ?_)
    rintro x ⟨g, i, j, hij, rfl⟩
    show f _ = 0
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact hc g | exact hodd g _ _ (by decide)
  obtain ⟨g', hg'⟩ : ∃ g, f (S.u.r g 0 2) ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hM (Ideal.span_le.2 ?_)
    rintro x ⟨g, i, j, hij, rfl⟩
    show f _ = 0
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | exact hc g | exact hodd g _ _ (by decide)
  refine two_dim W (fun v hv => ?_) _ _ (hW g (Subgroup.mem_top g)) (hW g' (Subgroup.mem_top g')) hg hg'
  convert hspan _ hid v hv using 1
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.single]
end UpperTheory.V.Fr
