-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LimV.BlockTy.slice_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:17:04.719907+00:00
-- url     : https://prove2.me/submissions/0d496dd5-bd71-48a6-a4ee-ee997144aafd

import Mathlib
import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_87.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacter
import Definitions.hex_02.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedSecondBlockRestriction
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_a1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitBlockTypes
import Theorems.hex_ef.hex_92.Thm_GlobalTheory_CompanionTheory_LimV_BlockTy_mem_rs
import Theorems.hex_b4.hex_f8.Thm_GlobalTheory_CompanionTheory_LimV_BlockTy_translate_mem_coreL
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3c.hex_c7.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_finGL_right
import Theorems.hex_11.hex_ea.Thm_GlobalTheory_CompanionTheory_CTFin_Slice1_lev_infGL_right
import Theorems.hex_f4.hex_4a.Thm_GlobalTheory_CompanionTheory_LimV_SliceR_lev_finGL_right
import Theorems.hex_ad.hex_d6.Thm_GlobalTheory_CompanionTheory_LimV_SliceR_lev_infGL_right
import Theorems.hex_dd.hex_3d.Thm_GlobalTheory_CompanionTheory_LimV_SliceR_mem_levelTwo
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV GlobalTheory.CompanionTheory.LimV.BlockTy
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N r s : ℕ}
namespace GlobalTheory.CompanionTheory.LimV.BlockTy
theorem _root_.solution {K : Subgroup (GL (Fin (r + s)) (Af E))} {W : Submodule ℂ (Kinf E (r + s) → ℂ)}
    {f : GA E (r + s) → ℂ} (hf : f ∈ typeF K W) (k : Kinf E (r + s)) (t : GL (Fin (r + s)) (Af E)) (x : GA E r) :
    (fun y : GA E s => f (lev (Ad E) r s (x, y) * cf (r + s) k t)) ∈ typeF (SliceR.levelTwo K t) (resR r s W) := by
  refine ⟨fun u hu g => ?_, fun g => ?_⟩
  · change f (lev (Ad E) r s (x, g * finGL E s u) * cf (r + s) k t) = f (lev (Ad E) r s (x, g) * cf (r + s) k t)
    rw [SliceR.lev_finGL_right]
    exact hf.1 _ (SliceR.mem_levelTwo.1 hu) _
  · refine ⟨_, mem_rs (translate_mem_coreL hf.2 (lev (Ad E) r s (x, g) * finGL E (r + s) t)) k, ?_⟩
    funext κ
    change f _ = f (lev (Ad E) r s (x, g * infGL E s (Unitary.toUnits κ)) * cf (r + s) k t)
    rw [SliceR.lev_infGL_right]
end GlobalTheory.CompanionTheory.LimV.BlockTy
