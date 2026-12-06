-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.Law.val_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:45:42.657127+00:00
-- url     : https://prove2.me/submissions/7ea11d7d-08fc-42b7-a15b-805f34f490d0

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_eb.hex_11.Thm_GlobalTheory_Mem_Col2_Law_tr_mul
import Theorems.hex_05.hex_60.Thm_GlobalTheory_Mem_Col2_Law_cl_smul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Law
open Formalism.L2.Forms
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {n : ℕ}
  (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n)
namespace GlobalTheory.Mem.Col2.Law
theorem _root_.solution (hf : S.Free) (φ : S.Cl → Fr emb σ n → ℂ) (b : S.β) (g : S.G b) (d : S.D b) :
    S.trTo emb σ b (g • d) (φ (S.cl b (g • d))) = S.tr emb σ b g (S.trTo emb σ b d (φ (S.cl b d))) := by
  have e : (Quotient.mk (MulAction.orbitRel (S.G b) (S.D b)) (g • d)) = Quotient.mk _ d := Quotient.sound ⟨g, rfl⟩
  have h1 : S.mv b (g • d) • S.rp b (Quotient.mk _ (g • d)) = g • d := S.mv_smul b (g • d)
  have h2 : S.mv b d • S.rp b (Quotient.mk _ d) = d := S.mv_smul b d
  rw [e] at h1
  have h3 : S.mv b (g • d) = g * S.mv b d := by
    have := hf b ((g * S.mv b d)⁻¹ * S.mv b (g • d)) (S.rp b (Quotient.mk _ d)) (by
      rw [mul_smul, h1, inv_smul_eq_iff, mul_smul, h2])
    exact (inv_mul_eq_one.1 this).symm
  unfold GStep.trTo
  rw [h3, tr_mul, cl_smul]
end GlobalTheory.Mem.Col2.Law
