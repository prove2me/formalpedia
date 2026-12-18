-- Prove2me | solution 1 for GlobalTheory.Dieu.Glue.semiThrough_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T02:31:07.686802+00:00
-- url     : https://prove2.me/submissions/387e4d27-c0d2-4fa6-8a0c-5f2cfdc7aa41

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KatzEtDualOfIso
import Definitions.hex_bc.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConnIsEtSplitting
import Definitions.hex_62.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomEqZeroOfIsConnOfIsEt
import Definitions.hex_0e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPullbackAddAndPrimeSmulId
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearHomConnectedFactorThroughPartStatement
import Definitions.hex_14.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearHomEtaleFactorThroughPartStatement
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDieudonneFunctorGluedConnectedEtale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Dieu GlobalTheory.Dieu.Glue
variable {p : ℕ}
namespace GlobalTheory.Dieu.Glue
theorem _root_.solution {k k' : Type} [CommRing k] [CommRing k'] {σ : k →+* k'} {G' A' : PDivGroup p k'}
    {G A : PDivGroup p k} (i : A' ⟶ G') (s : SemiHom σ G' G) (q : G ⟶ A) (n : ℕ) (a : A.A n) :
    (semiThrough i s q).app n a = i.app n (s.app n (q.app n a)) := rfl
end GlobalTheory.Dieu.Glue
