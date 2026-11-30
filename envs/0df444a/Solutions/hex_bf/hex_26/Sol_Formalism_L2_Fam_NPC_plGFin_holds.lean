-- Prove2me | solution 1 for Formalism.L2.Fam.NPC.plGFin_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:58:06.440192+00:00
-- url     : https://prove2.me/submissions/9a0ebc76-e0d3-47a0-8351-9cc5be01a242

import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_92.hex_ae.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExistsTameGen
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_ea.hex_ff.Def_Formalism_LocalToGlobal_NumberFieldFamilies_NPartCNd
import Theorems.hex_10.hex_8f.Thm_Formalism_GaloisCohomology_above_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Module Module.End Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.NPC
variable {R : Ranks} (H : Host R) (what₂ : Rows.Data R)
attribute [instance] LocBase0.ringOc LocBase0.domOc LocBase0.dvrOc LocBase0.topOc LocBase0.trOc LocBase0.acgV LocBase0.modV
  LocBase0.modVO LocBase0.towV
namespace Formalism.L2.Fam.NPC
theorem _root_.solution : PlGFin H := fun k => by
  haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩
  exact (Formalism.GaloisCohomology.above_finite (F := maximalRealSubfield H.E) (H.g k)).to_subtype
end Formalism.L2.Fam.NPC
