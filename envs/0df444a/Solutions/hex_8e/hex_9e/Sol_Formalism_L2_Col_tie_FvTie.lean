-- Prove2me | solution 1 for Formalism.L2.Col.tie_FvTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T06:07:13.946714+00:00
-- url     : https://prove2.me/submissions/9de04739-0dab-441e-8072-9d686f43a771

import Definitions.hex_3b.hex_b5.Def_Formalism_LocalToGlobal_Columns_TiedLv
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Theorems.hex_f4.hex_0b.Thm_P2M_Formalism_L2_Col_fv_tie__f4f4cdfcf91c
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.UG.P
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)
variable (hS : DecoPtSurj hc n (Pr.vT u) Pr.vGs) (hs : ∀ c, decoCls n (Pr.vT u) Pr.vGs Λ.grp (s c) = c)
  (Q : StepCrd Pr σ₀ n fun c => (s c).1.L)
set_option maxHeartbeats 1000000
namespace Formalism.L2.Col
theorem _root_.solution (P : Pr.vT u) (c : DecoCl n (Pr.vT u) Pr.vGs Λ.grp)
    (z : ↥(Formalism.L2.Forms.dualL (hc.sig : X.E →+* X.E) Q.J (Q.lat c)))
    (hz : ((bc (prV (E := X.E) (tieEV hc hX hPr u P).1) ((clsG hc hX hPr σ₀ u Λ c₀ s hS hs Q).y c).1)⁻¹).1 *ᵥ
        (fun a => inclE (F := X.F) ((tieEV hc hX hPr u P).1.adicCompletion X.F) (z.1 a)) ∈
      latS (F := X.F) ((tieEV hc hX hPr u P).1.adicCompletion X.F) (intV X.E (tieEV hc hX hPr u P).1)
        (Submodule.span (𝓞 X.E) (dualSet (hc.sig : X.E →+* X.E) Q.J (clsG hc hX hPr σ₀ u Λ c₀ s hS hs Q).lev.Lb))) :
    (s c).fv P (tiePr hc hPr σ₀ u s Q P c z) =
      tieFMe hc hX hPr σ₀ u Λ c₀ s hS hs Q P
        ((clsG hc hX hPr σ₀ u Λ c₀ s hS hs Q).lev.fT (tieEV hc hX hPr u P).1 (tieEV hc hX hPr u P).2 ⟨_, hz⟩) := by
  have hzL : z.1 ∈ (s c).1.Lsh := (tie_Ld_eq hc σ₀ u s Q c) ▸ z.2
  refine (tie_fv hc hPr σ₀ u s Q P c z).trans ?_
  obtain ⟨J, f, bad, emb, lat, l0, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Q
  exact fv_tie₁ hc hX hPr u c₀ _ (ptOfD hc n (Pr.vT u) Pr.vGs c₀ (s c)).2 (s c)
    (decoOfD_ptOfD hc n (Pr.vT u) Pr.vGs hS c₀ (s c)) P z.1 hzL hz
end Formalism.L2.Col
