-- Prove2me | solution 1 for GlobalTheory.EtC.Jsec_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T23:28:48.036839+00:00
-- url     : https://prove2.me/submissions/51434d00-af9c-4c56-bd9b-106714acd3e5

import Mathlib
import Definitions.hex_aa.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveBundleFormulaOfUnitOnEtalePoints
import Definitions.hex_01.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivV
import Definitions.hex_2f.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CotDComp
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
import Definitions.hex_b9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturalityStatement
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjBundleModelCochainComplexIsStrictlyGEStatement
import Definitions.hex_d9.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveProjBundleModelCochainComplexXStatement
import Definitions.hex_3d.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiscreteSpaceCocycleVanishingPosStatement
import Definitions.hex_89.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainMapOfFibreCocyclePairingStatement
import Definitions.hex_6c.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteProjBundleModelCohomologyEquivProdFibreStatement
import Definitions.hex_53.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupProductDiscreteSpaceFibreEqPairingStatement
import Definitions.hex_59.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoTrivialProjBundleProdFibreStatement
import Definitions.hex_1d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackProjBundleFormulaMapOfFactorStatement
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveCochainModelTrivialProjectiveBund

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC GlobalTheory.EtC.CupSpec
open GlobalTheory GlobalTheory.EtC
variable {q : ℕ}
namespace GlobalTheory.EtC
theorem _root_.solution {N : ℕ} {I : Cx (ZMod q)} {n : ℤ} {U : Scheme.{0}} {ι : Type} (t : Finset ι)
    (c : ι → Cochain ((chains (ZMod q)).obj (sch.obj U ⨯ fibQ q N)) I n) : Jsec (∑ j ∈ t, c j) = ∑ j ∈ t, Jsec (c j) :=
  map_sum ((toSheafify Scheme.etaleTopology.{0} (cotPre (ZMod q) q N I n)).app (op U)).hom c t
end GlobalTheory.EtC
