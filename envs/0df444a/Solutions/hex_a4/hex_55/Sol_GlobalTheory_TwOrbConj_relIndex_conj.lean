-- Prove2me | solution 1 for GlobalTheory.TwOrbConj.relIndex_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:16:00.809931+00:00
-- url     : https://prove2.me/submissions/962b337c-eb2a-4050-baf9-12e090e018f9

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_db.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralTwistedConjInvariant
import Theorems.hex_1d.hex_80.Thm_GlobalTheory_TwOrbConj_cptPart_map
import Theorems.hex_47.hex_3f.Thm_GlobalTheory_TwOrbConj_relIndex_map_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwOrbConj
variable {G : Type} [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
theorem solution (c : G) (T T' L L' : Subgroup G) (hT : T' = T.map (MulAut.conj c).toMonoidHom)
    (hL : L' = L.map (MulAut.conj c).toMonoidHom) :
    (T' ⊓ L').relIndex (GlobalTheory.BCT.cptPart T') = (T ⊓ L).relIndex (GlobalTheory.BCT.cptPart T) := by
  subst hT hL
  rw [← Subgroup.map_inf_eq _ _ _ (MulAut.conj c).injective, cptPart_map, relIndex_map_equiv]
