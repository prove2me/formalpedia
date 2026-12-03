-- Prove2me | solution 1 for Formalism.L2.G.Cmp.valC_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T08:58:07.93448+00:00
-- url     : https://prove2.me/submissions/4c1f349f-2dbf-4be0-b175-7c64d69e3726

import Definitions.hex_f7.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValUniqOf
import Definitions.hex_99.hex_c5.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_IsLatTupSmulIff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ce.hex_1c.Thm_Formalism_L2_G_Cmp_CmpTie_val_equiv
import Theorems.hex_40.hex_be.Thm_Formalism_L2_G_Cmp_frames_tr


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
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
  {S : StepLevel F E σ J T f bad} {emb : Tau → E →+* ℂ} {embLL : LL →+* ℂ}
  {G : GAtP p} {e : LL →+* G.Kf} {A : LocAt F E n G} {pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau}
  {V cls : Type} [AddCommGroup V] [Module LL V] {embV : V →ₛₗ[embLL] (cls → Frames (gramC J emb) → ℂ)}
  {yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F)}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (tE : Tau → E →+* LL) (htE : ∀ τ x, embLL (tE τ x) = emb τ x)
    (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (hBs : cT (σ : E →+* E) A.B.1 * J * A.B.1 = 1) (hA : A.ActB)
    (hex : ValEx S emb embLL G A pos embV yc)
    (hpos : ∀ v (s : Fin (G.P.n' v)) (x : E),
      e (tE (pos ⟨v, s⟩) (if Even s.val then x else σ x)) = G.P.ι v ((G.P.σ v ^ s.val) (A.iw v x)))
    (hchi : ∀ i (γ : (G.lev i).Γ) (κ : S.U), A.IsAway i γ κ.1 →
      ∃ r : LL, embLL r = (S.chi κ : ℂ) ∧ algebraMap G.O G.Kf ((G.lev i).χ γ : G.O) * e r = 1)
    (hi : EvInj emb G A pos (J := J)) (hp : PtEx S G A yc)
    (x : V) (i : G.comp) (γ : (G.lev i).Γ) (hγ : A.gamI i γ ∈ UJ (σ : E →+* E) J) (κ : S.U) (hκ : A.IsAway i γ κ.1)
    (r : LL) (hr : embLL r = (S.chi κ : ℂ)) (L : G.P.Tup) (hL : G.P.IsLatTup L) :
    r • valC S emb embLL G A pos embV yc x i ((G.lev i).smul γ L) =
      natActR G.P LL (blkLL A σ tE pos (A.gamI i γ)) (valC S emb embLL G A pos embV yc x i L) := by
  choose g0 hg0 hLg using hL
  let g : ∀ v, GL (Fin (G.P.m + 1)) (G.P.Qq v) := fun v => ((Matrix.isUnit_iff_isUnit_det _).2 (hg0 v)).unit
  have hg : ∀ v, L v = colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v)) := hLg
  obtain ⟨c, γ₀, κ₀, hγ₀, hpt⟩ := hp i g
  apply MvPolynomial.map_injective embLL embLL.injective
  apply sub_eq_zero.1
  apply hi
  funext z
  obtain ⟨z₁, hz₁⟩ := frames_tr emb hc (A.gamI i γ) hγ z
  obtain ⟨z₂, hz₂⟩ := frames_tr emb hc γ₀ hγ₀ z₁
  have h := (cmpC_tie (e := e) tE hex hpos hchi).val_equiv htE hBs hA x i L g hg γ hγ κ hκ c γ₀ hγ₀ κ₀ hpt z z₁ z₂ hz₁ hz₂
  rw [map_sub, Pi.sub_apply, map_smul', map_smul, Pi.smul_apply, smul_eq_mul, hr]
  exact sub_eq_zero.2 h
end Formalism.L2.G.Cmp
