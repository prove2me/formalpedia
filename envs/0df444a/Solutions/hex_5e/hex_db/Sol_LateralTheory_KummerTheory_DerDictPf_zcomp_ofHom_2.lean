-- Prove2me | solution 2 for LateralTheory.KummerTheory.DerDictPf.zcomp_ofHom
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:06:52.00388+00:00
-- url     : https://prove2.me/submissions/b6f08d9d-74c3-4493-a2b8-d9c834cc770f

import Definitions.hex_2b.hex_b2.Def_Development_EtaleCohomology_KummerTheory_BockCut
import Definitions.hex_aa.hex_3c.Def_Development_EtaleCohomology_KummerTheory_DerDictPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.DerDictPf
theorem solution {C : Type*} [Category C] [Preadditive C] {K L M : CochainComplex C ℤ} {n : ℤ}
    (c : Cocycle K L n) (g : L ⟶ M) : zcomp c (Cocycle.ofHom g) (add_zero n) = c.postcomp g := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
