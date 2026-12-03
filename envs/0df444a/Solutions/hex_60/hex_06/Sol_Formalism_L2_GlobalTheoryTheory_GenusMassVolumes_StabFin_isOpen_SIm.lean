-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin.isOpen_SIm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:38.727968+00:00
-- url     : https://prove2.me/submissions/b24d80a2-a98c-4003-80ab-cf97211f3f67

import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_2a.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_ExistsDenOfIsCompact
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_aa.hex_59.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EmbeddingTypeJumps
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Theorems.hex_41.hex_54.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_isModTopF
import Theorems.hex_de.hex_ef.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_isOpen_SI
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.L2.GlobalTheoryTheory.FiltrationBoundaryCriterion.CompactFixesLatticeTheory (SS intOE intAd)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
theorem _root_.solution (r : F) : IsOpen {x : Af F ⊗[F] E | r • x ∈ SI F E} := by
  have := isModTopF (F := F) (E := E)
  have e : (fun x : Af F ⊗[F] E => r • x) = fun x => algebraMap F (Af F) r • x :=
    funext fun x => (algebraMap_smul (Af F) r x).symm
  have hc : Continuous fun x : Af F ⊗[F] E => r • x := by rw [e]; exact continuous_const_smul _
  exact isOpen_SI.preimage hc
end Formalism.L2.GlobalTheoryTheory.GenusMassVolumes.StabFin
