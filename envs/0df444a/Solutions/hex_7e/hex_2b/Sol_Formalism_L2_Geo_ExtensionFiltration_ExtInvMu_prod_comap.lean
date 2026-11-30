-- Prove2me | solution 1 for Formalism.L2.Geo.ExtensionFiltration.ExtInvMu.prod_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:37:14.226622+00:00
-- url     : https://prove2.me/submissions/67bd0749-4f32-4742-aa30-5905783ccd51

import Definitions.hex_5b.hex_de.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuA
import Definitions.hex_e2.hex_1b.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PExtInvMuB
import Theorems.hex_26.hex_c4.Thm_Formalism_L2_Geo_ExtensionFiltration_ExtInvMu_card_fiber
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Geo Formalism.L2.Geo.ExtensionFiltration Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Geo.ExtensionFiltration.ExtInvSk
variable (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K']
namespace Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
theorem _root_.solution [IsTotallyComplex K] (g : InfinitePlace K → ℝ) :
    ∏ v' : InfinitePlace K', g (v'.comap (algebraMap K K')) = (∏ v, g v) ^ finrank K K' := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ (fun v' : InfinitePlace K' => v'.comap (algebraMap K K'))
    (fun v' => g (v'.comap (algebraMap K K'))), ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_congr rfl (fun v' hv' => congrArg g (Finset.mem_filter.1 hv').2),
    Finset.prod_const]
  congr 1
  convert card_fiber K K' v
end Formalism.L2.Geo.ExtensionFiltration.ExtInvMu
