-- Prove2me | solution 1 for Formalism.L2.G.Cmp.actX_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T05:35:53.112136+00:00
-- url     : https://prove2.me/submissions/da7d7c09-bea7-490e-84db-4896d0d6bd2e

import Definitions.hex_2a.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValRat
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Theorems.hex_c4.hex_02.Thm_Formalism_L2_G_Cmp_gPos_act
import Theorems.hex_b3.hex_ae.Thm_Formalism_L2_G_Cmp_map_natActR
import Theorems.hex_37.hex_5e.Thm_Formalism_L2_G_Cmp_natAct_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ} {G : GAtP p}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (A : LocAt F E n G) (tE : Tau → E →+* LL) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
    (e : LL →+* G.Kf) (hA : A.ActB)
    (hpos : ∀ v (s : Fin (G.P.n' v)) (x : E),
      e (tE (pos ⟨v, s⟩) (if Even s.val then x else σ x)) = G.P.ι v ((G.P.σ v ^ s.val) (A.iw v x)))
    (i : G.comp) (γ : (G.lev i).Γ) (Q : XR G.P LL) :
    (G.lev i).actX γ (MvPolynomial.map e Q) =
      MvPolynomial.map e (natActR G.P LL (blkLL A σ tE pos (A.gamI i γ)) Q) := by
  unfold Level.actX
  rw [natAct_eq, map_natActR]
  congr 2
  funext v s
  exact gPos_act A tE pos e hA hpos i γ v s
end Formalism.L2.G.Cmp
