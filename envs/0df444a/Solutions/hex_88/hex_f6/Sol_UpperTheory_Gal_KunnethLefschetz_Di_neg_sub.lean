-- Prove2me | solution 1 for UpperTheory.Gal.KunnethLefschetz.Di.neg_sub
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:38:19.418202+00:00
-- url     : https://prove2.me/submissions/3ec84bfc-8e66-49fe-99df-0b63737526d6

import Definitions.hex_94.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_ProjectiveBundleFormulaTorsion
import Definitions.hex_4d.hex_7c.Def_Development_EtaleCohomology_EtaleTrace_LRingPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Definitions.hex_7f.hex_82.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_DiagonalPullbacks_UntwZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.EtaleTrace CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open scoped TensorProduct
open UpperTheory UpperTheory.Gal UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.Di
theorem solution (hI : In) (l : ℕ) [Fact l.Prime] (X : Scheme.{0}) (n : ℤ) (hn : n < 0) : Subsingleton (V l X n) := by
  have h : Subsingleton (Hl l (sch.obj X) n 0) :=
    ⟨fun a b => Subtype.ext (funext fun j => ((hI.a9 (ZMod (l ^ j)) (tw (l ^ j) 0)).1 (sch.obj X) n hn).elim _ _)⟩
  refine subsingleton_of_forall_eq 0 fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => rfl
  | add a b ha hb => rw [ha, hb, add_zero]
  | tmul a x => rw [Subsingleton.elim x 0, TensorProduct.tmul_zero]
