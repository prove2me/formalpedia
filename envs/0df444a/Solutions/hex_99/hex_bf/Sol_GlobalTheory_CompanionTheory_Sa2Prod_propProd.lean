-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Sa2Prod.propProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:53:34.213689+00:00
-- url     : https://prove2.me/submissions/bc5ae442-5200-4fa4-9745-fbb04dca4885

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct
import Theorems.hex_0d.hex_90.Thm_GlobalTheory_CompanionTheory_Sa2Prod_idem_mul
import Theorems.hex_48.hex_8d.Thm_GlobalTheory_CompanionTheory_Sa2Prod_truncHA_mem
import Theorems.hex_82.hex_55.Thm_GlobalTheory_CompanionTheory_Sa2Prod_tendsto_truncHA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c3.hex_5e.Thm_GlobalTheory_Published_StrongApprox_exists_isPlacesIdem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Sa2Prod
namespace GlobalTheory.CompanionTheory.Sa2Prod
theorem _root_.solution : Sa2.PropProd := by
  intro F E _ _ _ _ _ σ M J N hN hS g hg
  classical
  choose d hd using fun T : Finset (HeightOneSpectrum (𝓞 F)) =>
    GlobalTheory.Published.StrongApprox.exists_isPlacesIdem (F := F) Finset.univ T
  have hi : ∀ T, algebraMap (AF F) (AF F ⊗[F] E) (d T) * algebraMap (AF F) (AF F ⊗[F] E) (d T) =
      algebraMap (AF F) (AF F ⊗[F] E) (d T) := fun T => by rw [← map_mul, idem_mul (hd T)]
  exact hN.mem_of_tendsto (tendsto_truncHA σ J d hd hi g)
    (Eventually.of_forall fun T => hS _ _ _ (hd T) (truncHA_mem σ J (hi T) hg))
end GlobalTheory.CompanionTheory.Sa2Prod
