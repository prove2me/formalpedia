-- Prove2me | solution 1 for Formalism.L2.Col.levPack_frLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-10T09:48:48.268421+00:00
-- url     : https://prove2.me/submissions/11197751-ddae-41d8-ac52-9ed8a8f7d6c9

import Definitions.hex_89.hex_ba.Def_Formalism_LocalToGlobal_Columns_JointLevelFrameZero
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_95.hex_93.Def_Formalism_LocalToGlobal_Columns_LevPackFrLat
import Theorems.hex_6b.hex_87.Thm_Formalism_L2_Col_gco_fr_lat
import Theorems.hex_78.hex_93.Thm_Formalism_L2_Col_mem_plUnder_iff_norm
import Theorems.hex_d7.hex_4c.Thm_Formalism_L2_Forms_reL_rfl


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
  (c₀ : DiaG X.E (Pr.vT u)) (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)
  (hS : DecoPtSurj hc n (Pr.vT u) Pr.vGs) (hs : ∀ c, decoCls n (Pr.vT u) Pr.vGs Λ.grp (s c) = c) (hK : LocalLevelIsKOneAtT hc u Λ)
namespace Formalism.L2.Col
theorem _root_.solution (S : GSplit (Pr := Pr) hc) (H : HCrd Pr n fun c => (s c).1.L) (i : Fin 2) (v : HeightOneSpectrum (𝓞 X.F))
    (h : (Pr.g i : 𝓞 X.F) ∈ v.asIdeal) (t : Fin H.n' → v.adicCompletion X.F) :
    (∃ x ∈ Formalism.L2.Herm.locL v (levPack hc hX hPr σ₀ u Λ c₀ s hS hs hK H).lev.Lb, ∀ b, (S.sp i v h (x b)).1 = t b) ↔
      ∀ b, (((1 : GL (Fin H.n') (v.adicCompletion X.F))⁻¹ : GL (Fin H.n') (v.adicCompletion X.F)) :
        Matrix (Fin H.n') (Fin H.n') (v.adicCompletion X.F)).mulVec t b ∈ v.adicCompletionIntegers X.F := by
  obtain ⟨n', hn, J, rfl, f, rfl, bad, rfl, lat, hlat⟩ := H
  subst hn
  obtain rfl : lat = fun c => (s c).1.L := funext fun c => (hlat c).trans (Formalism.L2.Forms.reL_rfl _)
  refine gco_fr_lat _ (Pr.vT u) v (S.sp i v h) (S.sp_alg i v h) ?_ t
  intro hT
  have h1 : (Pr.T u : 𝓞 X.F) ∈ v.asIdeal :=
    (mem_plUnder_iff_norm hc (rls_vT_iff hX hPr u) (Pr.T u) (hPr.piT_norm u) v).1 hT
  exact rls_T_notUnder hPr u v h1 ((th_plUnder_vGs hc hPr v).2 (by fin_cases i; exact Or.inl h; exact Or.inr h))
end Formalism.L2.Col
