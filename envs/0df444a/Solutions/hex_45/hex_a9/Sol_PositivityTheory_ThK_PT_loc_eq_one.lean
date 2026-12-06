-- Prove2me | solution 1 for PositivityTheory.ThK.PT.loc_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:24:33.432031+00:00
-- url     : https://prove2.me/submissions/74c3aa47-a4f3-41e5-9bb5-79c1d0d90905

import Definitions.hex_8e.hex_bc.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleAlg
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_cd.hex_fb.Def_Development_WeilBound_CoreStatements_LocalThetaKernels_IwasAd
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_21.hex_24.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_HypothesesAtTripleLoc
import Theorems.hex_a5.hex_02.Thm_GlobalTheory_LFun_isUnram_iff
import Theorems.hex_00.hex_72.Thm_GlobalTheory_LFun_isUnram_of_isInertAt
import Theorems.hex_cb.hex_9e.Thm_GlobalTheory_LFun_valued_complMap
import Theorems.hex_cd.hex_fe.Thm_PositivityTheory_ThK_PT_locChar_eq
import Theorems.hex_6e.hex_ad.Thm_PositivityTheory_ThK_PT_loc_algebraMap
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
namespace InertChart
end InertChart
end GlobalTheory.LFun
end
end
section
noncomputable section
namespace GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.MainNotions.SchurIrreducible (IsSplit)
open GlobalTheory.LGrp (bcParam)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
section Compl
variable {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 E)}
end Compl
end GlobalTheory.LFun
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.PT
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Topology GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Neutral.B1 (localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n d : ℕ}
  {v : Pl F} {w : HeightOneSpectrum (𝓞 E)}
theorem solution (hw : IsInertAt F E v w) {χ : Chr F E} (hu : UnrAt χ w)
    (h1 : ∀ a, χ (Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) a) = 1) {χv : (Ev E v)ˣ →* Circle}
    (H : IsLocChar χ v χv) : χv = 1 := MonoidHom.ext fun y => by
  have h := (under_eq_iff hw w).2 rfl
  have h0 : Valued.v (toCompl h y) ≠ 0 := (Valuation.ne_zero_iff _).2 (y.isUnit.map (toCompl h)).ne_zero
  obtain ⟨x, hx⟩ := v.valuedAdicCompletion_surjective F (Valued.v (toCompl h y))
  have hx0 : x ≠ 0 := (Valuation.ne_zero_iff _).1 (hx ▸ h0)
  set s := Units.map (algebraMap (Fv F v) (Ev E v) : Fv F v →* Ev E v) (Units.mk0 x hx0) with hs
  have e1 : χv s = 1 := (loc_algebraMap H _).trans (h1 _)
  have e2 : Valued.v (toCompl h s) = Valued.v (toCompl h y) := by
    change Valued.v (toCompl h (x ⊗ₜ[F] 1)) = _
    rw [toCompl_tmul, map_one, mul_one, valued_complMap h hx0, isUnram_iff.1 (isUnram_of_isInertAt hw) w h, pow_one, hx]
  have e3 := hu (Units.map (toCompl h).toMonoidHom (y / s)) (by
    unfold Formalism.L2.Host.IsUnitAt
    rw [map_div, Units.val_div_eq_div_val, map_div₀]
    exact (div_eq_one_iff_eq (e2 ▸ h0)).2 e2.symm)
  have e4 : χv (y / s) = 1 := by
    rw [locChar_eq hw h H]
    exact Circle.ext (congrArg Units.val e3)
  rwa [map_div, e1, div_one] at e4
