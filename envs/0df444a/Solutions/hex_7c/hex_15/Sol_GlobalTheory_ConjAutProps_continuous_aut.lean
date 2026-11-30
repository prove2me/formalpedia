-- Prove2me | solution 1 for GlobalTheory.ConjAutProps.continuous_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:08:58.51804+00:00
-- url     : https://prove2.me/submissions/b127447e-ebbc-48a6-b789-c773ee9b9abf

import Mathlib
import Definitions.hex_55.hex_f2.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_SymplecticTensorMeasures
import Definitions.hex_df.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IntegralTransport
import Definitions.hex_e4.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousConjA
import Theorems.hex_17.hex_ec.Thm_GlobalTheory_ConjAutProps_continuous_conjA
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.SymplecticTensorMeasures (cE cE_cE cA_inc cA_cA ConjIsom conj_map_mem_unitaryGroup)
open GlobalTheory.LocWCompare
open scoped TensorProduct
open GlobalTheory GlobalTheory.ConjAutProps
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
namespace GlobalTheory.ConjAutProps
theorem _root_.solution (s : ConjIsom V) : Continuous s.aut := by
  have : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
  have : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) (AE D)
  have hm : Continuous (matHom V) := continuous_subtype_val
  have hmap : Continuous fun x : Matrix (Fin V.rank) (Fin V.rank) (AE D) => x.map (cA D) :=
    continuous_id.matrix_map (continuous_conjA D)
  have hc : Continuous (cG D V.rank) :=
    Units.continuous_iff.2 ⟨hmap.comp Units.continuous_val, hmap.comp Units.continuous_coe_inv⟩
  have h : Continuous fun g : GA D V => s.PA * cG D _ (matHom V g) * s.PA⁻¹ :=
    (continuous_const.mul (hc.comp hm)).mul continuous_const
  exact h.subtype_mk fun g => (s.aut g).2
end GlobalTheory.ConjAutProps
