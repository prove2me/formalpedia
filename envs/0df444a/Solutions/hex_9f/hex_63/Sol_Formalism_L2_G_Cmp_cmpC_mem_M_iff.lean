-- Prove2me | solution 1 for Formalism.L2.G.Cmp.cmpC_mem_M_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:13:34.334331+00:00
-- url     : https://prove2.me/submissions/833cb3eb-fc5c-4ba5-ab40-36986b4ec968

import Definitions.hex_f3.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemFunMod
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
import Theorems.hex_aa.hex_2b.Thm_Formalism_L2_G_Cmp_exists_bases
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_0a.hex_10.Thm_Formalism_L2_G_Cmp_cmpC_mem_funMod
import Theorems.hex_eb.hex_a1.Thm_Formalism_L2_G_Cmp_mem_funMod_iff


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
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {Tau : Type} [Fintype Tau] {LL : Type} [Field LL] {p : ℕ}
  (S : StepLevel F E σ J T f bad) (emb : Tau → E →+* ℂ) (embLL : LL →+* ℂ)
  (G : GAtP p) (e : LL →+* G.Kf) (A : LocAt F E n G) (pos : (Σ v : Fin G.P.nV, Fin (G.P.n' v)) ≃ Tau)
  {V cls : Type} [AddCommGroup V] [Module LL V] (embV : V →ₛₗ[embLL] (cls → Frames (gramC J emb) → ℂ))
  (yc : cls → UPts σ J (FiniteAdeleRing (𝓞 F) F))
variable {S emb embLL G e A pos embV yc}
namespace Formalism.L2.G.Cmp
theorem _root_.solution (tE : Tau → E →+* LL) (htE : ∀ τ x, embLL (tE τ x) = emb τ x)
    (hc : ∀ τ x, emb τ (σ x) = starRingEnd ℂ (emb τ x)) (hBs : cT (σ : E →+* E) A.B.1 * J * A.B.1 = 1) (hA : A.ActB)
    (hex : ValEx S emb embLL G A pos embV yc)
    (hpos : ∀ v (s : Fin (G.P.n' v)) (x : E),
      e (tE (pos ⟨v, s⟩) (if Even s.val then x else σ x)) = G.P.ι v ((G.P.σ v ^ s.val) (A.iw v x)))
    (hchi : ∀ i (γ : (G.lev i).Γ) (κ : S.U), A.IsAway i γ κ.1 →
      ∃ r : LL, embLL r = (S.chi κ : ℂ) ∧ algebraMap G.O G.Kf ((G.lev i).χ γ : G.O) * e r = 1)
    (hi : EvInj emb G A pos (J := J)) (hp : PtEx S G A yc) (hall : PtAll S G A yc)
    (hU : ∀ i (γ : (G.lev i).Γ), A.gamI i γ ∈ UJ (σ : E →+* E) J)
    (haw : ∀ i (γ : (G.lev i).Γ), ∃ κ : S.U, A.IsAway i γ κ.1)
    (IntAt : V → cls → Prop) (hloc : ValIntAt S emb embLL G e A pos embV yc IntAt) (x : V) :
    cmpC S emb embLL G e A pos embV yc x ∈ G.M ↔ ∀ c, IntAt x c := by
  constructor
  · intro hM c
    obtain ⟨i, g, γ, κ, hγ, hpt⟩ := hall c
    let L : G.P.Tup := fun v => colSpan (G.P.W v) (g v : Matrix (Fin (G.P.m + 1)) (Fin (G.P.m + 1)) (G.P.Qq v))
    have hL : G.P.IsLatTup L := fun v => ⟨_, (Matrix.isUnit_iff_isUnit_det _).1 (g v).isUnit, rfl⟩
    have hv : cmpC S emb embLL G e A pos embV yc x i L ∈ G.P.HtupW L :=
      ((mem_funMod_iff G G.P.HtupW _).1 hM i).1 L hL
    exact (hloc x i L c hL ⟨g, γ, κ, fun _ => rfl, hγ, hpt⟩).1 hv
  · intro hI
    refine cmpC_mem_funMod tE htE hc hBs hA hex hpos hchi hi hp hU haw G.P.HtupW x fun i L hL => ?_
    obtain ⟨g, hg⟩ := exists_bases hL
    obtain ⟨c, γ, κ, hγ, hpt⟩ := hp i g
    have h1 := (hloc x i L c hL ⟨g, γ, κ, hg, hγ, hpt⟩).2 (hI c)
    unfold cmpC at h1
    rwa [if_pos hL] at h1
end Formalism.L2.G.Cmp
