-- Prove2me | solution 1 for UpperTheory.Cb.BimoduleProjections.residue_algClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:51:50.894357+00:00
-- url     : https://prove2.me/submissions/a5a01410-4fcc-43ef-b5c0-86f7c12134db

import Mathlib
import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_9a.hex_20.Def_Development_EtaleCohomology_KummerTheory_FinSHInv
import Definitions.hex_db.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_GeometricFibreCohomologyConstant

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open UpperTheory UpperTheory.Cb UpperTheory.Cb.BimoduleProjections
namespace UpperTheory.Cb.BimoduleProjections
theorem _root_.solution {T : Type} [CommRing T] [IsLocalRing T] (h : AIC T) : IsAlgClosed (IsLocalRing.ResidueField T) := by
  refine IsAlgClosed.of_exists_root _ fun f hf hi => ?_
  have hl : f ∈ Polynomial.lifts (IsLocalRing.residue T) :=
    Polynomial.map_surjective _ IsLocalRing.residue_surjective f |>.choose_spec ▸ ⟨_, rfl⟩
  obtain ⟨P, hP, hd, hm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hf
  have hd0 : 0 < P.natDegree := by
    rw [hd]; exact hi.natDegree_pos
  obtain ⟨a, ha⟩ := h P hm hd0
  refine ⟨IsLocalRing.residue T a, ?_⟩
  rw [← hP, Polynomial.eval_map, Polynomial.eval₂_hom, ha, map_zero]
end UpperTheory.Cb.BimoduleProjections
