-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.St.isCompact_intF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:33:18.190541+00:00
-- url     : https://prove2.me/submissions/805a7168-a8b6-4e3a-b0f9-240047f7dad7

import Definitions.hex_ca.hex_6a.Def_Development_WeilBound_ThetaLifts_TowerModels_LeviAd
import Definitions.hex_ca.hex_42.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactOfUnits
import Theorems.hex_14.hex_69.Thm_GlobalTheory_AdelicUnitaryTop_compactSpace_adicCompletionIntegers
import Theorems.hex_df.hex_fc.Thm_GlobalTheory_Doubling_IsRightSmooth_continuous
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.St
open PositivityTheory.ThKG.Tow
open scoped TensorProduct Matrix Pointwise RestrictedProduct
open NumberField IsDedekindDomain Topology Filter GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
attribute [local instance] ae_ring ae_t2 ae_smul
namespace GlobalTheory.ThK.Dbl.St
theorem _root_.solution : IsCompact (intF F : Set (AF F)) := by
  haveI := GlobalTheory.AdelicUnitaryTop.compactSpace_adicCompletionIntegers F
  let s : (∀ v : Pl F, (v.adicCompletionIntegers F : Set (v.adicCompletion F))) → Af F :=
    RestrictedProduct.structureMap (fun v : Pl F => v.adicCompletion F)
      (fun v => (v.adicCompletionIntegers F : Set (v.adicCompletion F))) cofinite
  haveI : ∀ v : Pl F, CompactSpace (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := this
  have hs : Continuous s := RestrictedProduct.isEmbedding_structureMap.continuous
  have hc : Continuous fun x => pairA F 0 (s x) := continuous_const.prodMk hs
  convert isCompact_range hc using 1
  ext a
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun v => ⟨_, h2 v⟩, Prod.ext (evI_eq_zero.1 h1).symm ?_⟩
    exact RestrictedProduct.ext _ _ fun v => rfl
  · rintro ⟨x, rfl⟩
    exact ⟨evI_eq_zero.2 rfl, fun v => (x v).2⟩
end GlobalTheory.ThK.Dbl.St
