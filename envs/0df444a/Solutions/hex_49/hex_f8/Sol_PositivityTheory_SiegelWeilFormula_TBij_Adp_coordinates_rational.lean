-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.TBij.Adp.coordinates_rational
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T17:07:07.078918+00:00
-- url     : https://prove2.me/submissions/d10a37d7-c911-4958-afae-edffca0e4f7a

import Definitions.hex_31.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SySmulRight
import Definitions.hex_91.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SymplecticFormCoordinates
import Theorems.hex_4e.hex_4e.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_ek_rat
import Theorems.hex_27.hex_de.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_crd_incM
import Theorems.hex_e3.hex_39.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_xs_incM
import Theorems.hex_fa.hex_45.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_om_ratV
import Theorems.hex_3e.hex_fb.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_coordinates_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_52.hex_11.Thm_GlobalTheory_InertSelfDual_incM_mul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_47.hex_f2.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_eq
import Theorems.hex_1b.hex_19.Thm_PositivityTheory_SiegelWeilFormula_TBij_incM_mul
import Theorems.hex_b2.hex_17.Thm_PositivityTheory_SiegelWeilFormula_TBij_incM_transpose
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.TBij.Adp
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.TBij.Adp
theorem _root_.solution {κ : Type} [Fintype κ] (τ : κ ≃ Ix d) (x : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) E) :
    ∃ y z : κ → F, c0 d τ (incM F x) = ratV y z := by
  have hs : ∀ k, ∃ r : F, sy d (ek d (τ k) * (yy d)ᵀ) (incM F x) = algebraMap F (AF F) r := by
    intro k
    obtain ⟨M, hM⟩ := ek_rat d (τ k)
    rw [hM, yy, ← incM_transpose, ← incM_mul, sy_eq]
    obtain ⟨y, z, h⟩ := d.ok.dbl.rat (M * (d.b.1.toCols₂)ᵀ)
    obtain ⟨y', z', h'⟩ := d.ok.dbl.rat x
    exact ⟨om (y, z) (y', z'), by rw [h, h']; exact om_ratV y z y' z'⟩
  choose r hr using hs
  refine ⟨fun k => d.bs.repr (((x * ((d.b⁻¹ : GL (Fin d.n ⊕ Fin d.n) E).1)ᵀ).toCols₂) (τ k).1 (τ k).2.1) (τ k).2.2, r, ?_⟩
  rw [coordinates_apply, xs_incM]
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_)
  · exact crd_incM d _ (τ k)
  · exact hr k
end PositivityTheory.SiegelWeilFormula.TBij.Adp
