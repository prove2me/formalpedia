-- Prove2me | solution 1 for Formalism.L2.G.locGL_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:00:41.855143+00:00
-- url     : https://prove2.me/submissions/e075f948-9734-4264-98a6-8f3a6f7b0bfc

import Definitions.hex_08.hex_dd.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapENe
import Definitions.hex_39.hex_3d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_SplitUnitaryGroupIso
import Definitions.hex_ef.hex_96.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Transport
import Definitions.hex_21.hex_3f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_JPMemAwayP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG Formalism.MainNotions.G
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.G
variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : Type} [Fintype n] [DecidableEq n]
namespace Formalism.L2.G
theorem _root_.solution (σE : E →ₐ[F] E) (J : Matrix n n E) (hJ : IsHerm (σE : E →+* E) J) (hdet : IsUnit J.det)
    (R' : Type) [CommRing R'] [Algebra F R'] (φ : E ⊗[F] R' ≃+* R' × R')
    (hφ : ∀ x, φ (sigR σE R' x) = swapR R' (φ x)) (X : UPts σE J R') :
    locGL σE J hJ hdet R' φ hφ X = bc ((RingHom.fst R' R').comp φ.toRingHom) (X : GL n (E ⊗[F] R')) :=
  Classical.choose_spec (exists_locGL σE J hJ hdet R' φ hφ) X
end Formalism.L2.G
