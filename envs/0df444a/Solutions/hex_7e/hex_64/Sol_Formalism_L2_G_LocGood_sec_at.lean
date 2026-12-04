-- Prove2me | solution 1 for Formalism.L2.G.LocGood.sec_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T16:37:40.270146+00:00
-- url     : https://prove2.me/submissions/5ae0bb14-f8b7-46da-9eb8-2626464624bf

import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_a7.hex_91.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_FramesTr
import Definitions.hex_7f.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmApply
import Definitions.hex_21.hex_3f.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_JPMemAwayP
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_b5.hex_b0.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_EqOneOfPh
import Theorems.hex_67.hex_6f.Thm_Formalism_L2_G_LocGood_uGL_apply
import Theorems.hex_c4.hex_1d.Thm_Formalism_L2_G_bc_secAll_same


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.L2.G.Cmp Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {p : ℕ} {G : GAtP p}
open Formalism.L2.G.LocGood
variable {A : LocAt F E n G} (H : LocGood σ J A)
namespace Formalism.L2.G.LocGood
theorem _root_.solution (X : ∀ v : Fin G.P.nV, GL (Fin n) ((A.pl v).1.adicCompletion F)) (v : Fin G.P.nV) :
    bc (A.ph v) (bc (prV (E := E) (A.pl v).1) (H.sec X : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))) = X v := by
  have h1 := bc_secAll_same F E σ J (fun v => (A.pl v).1) (pl_inj A) v fun v => (H.uGL v).symm (X v)
  have h2 : bc (prV (E := E) (A.pl v).1) (H.sec X : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) =
      ((H.uGL v).symm (X v) : GL (Fin n) (E ⊗[F] (A.pl v).1.adicCompletion F)) := h1
  rw [h2, ← H.uGL_apply, MulEquiv.apply_symm_apply]
end Formalism.L2.G.LocGood
