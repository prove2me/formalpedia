-- Prove2me | solution 1 for UpperTheory.V.Pa.arSys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:10:28.080057+00:00
-- url     : https://prove2.me/submissions/d2c93790-798f-489e-9e00-131b98654392

import Definitions.hex_4a.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_EpsilonEtaMatrices_EpsilonEtaTensorDual
import Definitions.hex_39.hex_5a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_ArPres
import Definitions.hex_4e.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_PresCounts
import Definitions.hex_f1.hex_ea.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_UnrLoc
import Definitions.hex_22.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_ArPresAlt
import Definitions.hex_6c.hex_46.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_DegreeCountCohomology_ArSys
import Theorems.hex_be.hex_86.Thm_GlobalTheory_Published_PoitouTateDuality_odd
import Theorems.hex_db.hex_b3.Thm_UpperTheory_V_Pa_arPres
import Theorems.hex_0d.hex_7f.Thm_UpperTheory_V_Pa_presCounts
import Theorems.hex_21.hex_f3.Thm_UpperTheory_V_Pa_unrLoc
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
namespace UpperTheory.V.Pa
theorem _root_.solution :
    CohP → ∀ (l : ℕ) [Fact l.Prime] (L Ω : Type) [Field L] [NumberField L] [IsCMField L] [Field Ω] [Algebra L Ω] [IsAlgClosure L Ω] (s : HidaSetting l L Ω) (V0 : s.Lev) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] [Algebra ℤ_[l] O] (n : ℕ) (r : Resid V0.frame O n) (T : TWGrp (globOf r V0)) (_ : TWPl r T), V0.S' = s.S → Nonempty (ArSys T (Module.finrank ℚ (Lp L)) V0.frame.D0) := by
  intro hP l _ L Ω _ _ _ _ _ _ s V0 O _ _ _ _ _ n r T P hS
  choose a p h1 h2 h3 using arPres l L Ω s V0 O n r T P hS
  exact ⟨{
    a := a
    counts := fun N =>
      presCounts hP l _ _ _ _ (a N) (Lp L) Ω (p N) s.odd (unrLoc l L Ω s V0 O n r)
    dv := fun v : Vl l L => locDeg v.1
    dv_eq := fun N => funext (h1 N)
    d0 := h2
    ph := fun N j => (h3 N j).1
    ta := fun N j => (h3 N j).2 }⟩
end UpperTheory.V.Pa
