-- Prove2me | solution 1 for UpperTheory.projBundleData_isLocallySurjective_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T00:51:26.32315+00:00
-- url     : https://prove2.me/submissions/8a6f04a3-9305-4a7f-a394-802b674d13f4

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_4a.hex_c8.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataExistsSimplexOfRel
import Definitions.hex_b9.hex_54.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataIsLocallySurjectiveEtale
import Theorems.hex_cb.hex_66.Thm_UpperTheory_projBundleData_exists_simplex_of_rel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G
namespace UpperTheory
theorem _root_.solution :
    ∀ {T W : Scheme.{0}} {r : T ⟶ W} {d : ℕ} (P : PBData r d),
        Presheaf.IsLocallySurjective Scheme.etaleTopology.{0} (P.pS.app (op ⦋0⦌)) := by
  intro T W r d P
  apply Presheaf.isLocallySurjective_of_surjective
  intro U s
  obtain ⟨p, hp⟩ := Quotient.exists_rep (s : _root_.Quotient (P.relS (unop U)))
  obtain ⟨z, hz⟩ := UpperTheory.projBundleData_exists_simplex_of_rel P 0 (unop U) (fun _ => p) (fun _ _ => P.rel_refl _ p)
  refine ⟨z, ?_⟩
  rw [← hp]
  change Quotient.mk _ (P.sv z 0) = Quotient.mk _ p
  rw [hz]
end UpperTheory
