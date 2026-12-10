-- Prove2me | solution 1 for Formalism.L2.Col.tb_colDia_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:18:41.718771+00:00
-- url     : https://prove2.me/submissions/ce5c6373-8bb8-40c9-986b-d7bc4ad87c08

import Definitions.hex_83.hex_aa.Def_Formalism_LocalToGlobal_Columns_TiedXpU
import Definitions.hex_97.hex_af.Def_Formalism_LocalToGlobal_Columns_TiedFv
import Definitions.hex_84.hex_ab.Def_Formalism_LocalToGlobal_Columns_TiedXpB
import Theorems.hex_7a.hex_1a.Thm_Formalism_L2_Col_conj_piT_notMem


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {X : Fields} {Pr : Primes X} (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (u : Pr.Word)
  {n : ℕ} [NeZero n] (Λ : LevFam X.E X.K n Pr.vGs)
variable (c₀ : DiaG X.E (Pr.vT u))
variable (s : DecoCl n (Pr.vT u) Pr.vGs Λ.grp → DecoSet X.E n (Pr.vT u) Pr.vGs)
  (hS : DecoPtSurj hc n (Pr.vT u) Pr.vGs) (hs : ∀ c, decoCls n (Pr.vT u) Pr.vGs Λ.grp (s c) = c)
  (Q : StepCrd Pr σ₀ n fun c => (s c).1.L)
omit [NeZero n]
namespace Formalism.L2.Col
theorem _root_.solution (hPr : Pr.Ok) (u : Pr.Word) (R : Ranks) (P : Pr.vT u) :
    (colDia (X := X) (Pr := Pr) R u R.m P).1 = Ideal.Quotient.mk P.1.asIdeal (cO X.E (Pr.piT u)) := by
  have hu : IsUnit (Ideal.Quotient.mk P.1.asIdeal (X.conjO (Pr.piT u))) := by
    have hmax : P.1.asIdeal.IsMaximal := P.1.isMaximal
    let _ := Ideal.Quotient.field P.1.asIdeal
    exact isUnit_iff_ne_zero.2 fun h0 => conj_piT_notMem hPr u P (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  unfold colDia
  rw [if_neg (lt_irrefl _)]
  unfold diaT
  rw [dif_pos hu]
  rfl
end Formalism.L2.Col
