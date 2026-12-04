-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.OActSelf.oActSelf_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T00:28:33.858039+00:00
-- url     : https://prove2.me/submissions/9be007c4-17e3-4937-a3e2-ea69807f6e6d

import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOAct
import Definitions.hex_a9.hex_6f.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTSelf
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Theorems.hex_93.hex_6d.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_linAct_smul
import Theorems.hex_29.hex_9e.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_actCv_cv
import Theorems.hex_88.hex_71.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_actCv_lg
import Theorems.hex_0f.hex_b1.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_actCv_sg
import Theorems.hex_f9.hex_91.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_char_l
import Theorems.hex_86.hex_7d.Thm_Formalism_L2_FormalSeriesBounds_OActSelf_char_r
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_37.hex_35.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawCol_sg
import Theorems.hex_8c.hex_95.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_sg
import Theorems.hex_bd.hex_5e.Thm_Formalism_L2_FormalSeriesBounds_FBChart_rawSelf_u_integral
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_85.hex_13.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_sum
import Theorems.hex_cc.hex_83.Thm_Formalism_L2_FormalSeriesBounds_IndAr_Cg_symm
import Theorems.hex_ad.hex_e2.Thm_Formalism_L2_FormalSeriesBounds_OAct_tyS_smul
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_75.hex_c2.Thm_Formalism_L2_FormalSeriesBounds_subst_inCol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.OActSelf
open PartialDerivEval LogEx OActLog OActSg OAct
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.OActSelf
theorem _root_.solution : OActSelfSt := by
  intro C _ _ V O _ _ dd Y d _ I0 _ p g α x hx
  obtain ⟨γ, lam, hγ, hlam, hlg, hsg⟩ := hx
  obtain ⟨β, hβ⟩ : ∃ β : O, β = if g = 0 then α else star α := ⟨_, rfl⟩
  have hcl : ∀ c, p.em (p.ty0 c) β = p.em ((Y.rawSelf p).ty g c) α := fun c => by rw [hβ]; exact char_l p g α c
  have hcr : ∀ q, p.em (p.ty0 q) (star β) = p.em ((Y.rawSelf p).ty (1 - g) q) α := fun q => by
    rw [hβ]; exact char_r p g α q
  have hγc : ∀ col, IsCv V (fun i => γ (col, i)) := fun col i => hγ (col, i)
  set γ' : Fin 2 × Fin dd → PowerSeries C := fun z => actCv Y β (fun i => γ (z.1, i)) z.2 with hγ'def
  have hγ'cv : IsCv V γ' := fun z => actCv_cv Y β (hγc z.1) z.2
  have hγ'c : ∀ col, (fun i => γ' (col, i)) = actCv Y β (fun i => γ (col, i)) := fun col => rfl
  have along : ∀ δ : Fin 2 × Fin dd → PowerSeries C, IsCv V δ → ∀ c (f : MvPowerSeries (Fin dd) C),
      alongCv δ (inCol c f) = alongCv (fun i => δ (c, i)) f :=
    fun δ hδ c f => subst_inCol (fun z => (hδ z).1) c f
  have hsum : ∀ δ : Fin 2 × Fin dd → PowerSeries C, IsCv V δ → ∀ f : Fin 2 → MvPowerSeries (Fin dd) C,
      alongCv δ (∑ c, inCol c (f c)) = ∑ c, alongCv (fun i => δ (c, i)) (f c) := by
    intro δ hδ f
    have hS := hasSubst_of_constantCoeff_zero fun z => (hδ z).1
    unfold alongCv
    rw [← MvPowerSeries.coe_substAlgHom hS, map_sum, MvPowerSeries.coe_substAlgHom hS]
    exact Finset.sum_congr rfl fun c _ => along δ hδ c (f c)

  have he_col : ∀ (q : I0) (col : Fin 2), linAct (Y.B.A.act (star β)) (fun i => (Y.rawSelf p).u (1 - g) q (col, i)) =
      p.em ((Y.rawSelf p).ty (1 - g) q) α • (fun i => (Y.rawSelf p).u (1 - g) q (col, i)) := by
    intro q col
    show linAct (Y.B.A.act (star β)) (p.gm (p.ty0 q) col (1 - g) • p.e q) =
      p.em ((Y.rawSelf p).ty (1 - g) q) α • (p.gm (p.ty0 q) col (1 - g) • p.e q)
    rw [linAct_smul, p.e_eig q (star β), hcr q, smul_comm]
  choose Δ hΔ0 hΔi hΔeq using fun (q : I0) (col : Fin 2) =>
    actCv_sg Y β (hγc col) (fun i => (Y.rawSelf p).u (1 - g) q (col, i))
      (fun i => Y.rawSelf_u_integral p (1 - g) q (col, i)) _ (he_col q col)
  have hE : ∀ q : I0, alongCv γ' ((Y.rawSelf p).sg ((Y.rawSelf p).u (1 - g) q)) =
      p.em ((Y.rawSelf p).ty (1 - g) q) α • alongCv γ ((Y.rawSelf p).sg ((Y.rawSelf p).u (1 - g) q)) +
        ∑ col, Δ q col := by
    intro q
    rw [Y.rawSelf_sg p, hsum γ' hγ'cv, hsum γ hγ, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun col _ => ?_
    rw [Y.rawCol_sg, hγ'c col, hΔeq q col]
  set lam' : I0 → PowerSeries C := fun q => p.em ((Y.rawSelf p).ty (1 - g) q) α • lam q + ∑ col, Δ q col
    with hlam'def
  have hlam'cv : IsCv V lam' := by
    intro q
    refine ⟨?_, fun n => ?_⟩
    · rw [hlam'def]
      simp only
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, PowerSeries.coeff_smul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, (hlam q).1, map_sum]
      simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, hΔ0, Finset.sum_const_zero, smul_eq_mul, mul_zero,
        add_zero]
    · rw [hlam'def]
      simp only
      rw [map_add, PowerSeries.coeff_smul, smul_eq_mul, map_sum]
      exact ((p.em_int _ α).mul_int ((hlam q).2 n)).add (VF.Ge.sum fun col _ => hΔi q col n)
  refine ⟨γ', lam', hγ'cv, hlam'cv, fun z => ?_, fun q => ?_⟩
  ·
    obtain ⟨col, i⟩ := z
    simp only [tyS_smul, RawChart.tyC, Sum.elim_inl]
    have hu : ∀ c, ∑ j, linM (Y.B.A.act β) i j * (Y.rawSelf p).u g c (col, j) =
        p.em ((Y.rawSelf p).ty g c) α * (Y.rawSelf p).u g c (col, i) := by
      intro c
      have h1 : ∑ j, linM (Y.B.A.act β) i j * p.e c j = p.em (p.ty0 c) β * p.e c i := congrFun (p.e_eig c β) i
      show ∑ j, linM (Y.B.A.act β) i j * (p.gm (p.ty0 c) col g * p.e c j) =
        p.em ((Y.rawSelf p).ty g c) α * (p.gm (p.ty0 c) col g * p.e c i)
      calc ∑ j, linM (Y.B.A.act β) i j * (p.gm (p.ty0 c) col g * p.e c j)
          = p.gm (p.ty0 c) col g * ∑ j, linM (Y.B.A.act β) i j * p.e c j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        _ = p.gm (p.ty0 c) col g * (p.em (p.ty0 c) β * p.e c i) := by rw [h1]
        _ = p.em ((Y.rawSelf p).ty g c) α * (p.gm (p.ty0 c) col g * p.e c i) := by rw [hcl c]; ring
    rw [show (Y.rawSelf p).lg (col, i) = inCol col (un1 (Y.lg i)) from rfl, along γ' hγ'cv, hγ'c col,
      actCv_lg Y β (hγc col)]
    simp only [show ∀ j, alongCv (fun i => γ (col, i)) (un1 (Y.lg j)) = alongCv γ ((Y.rawSelf p).lg (col, j)) from
      fun j => (along γ hγ col _).symm, hlg, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_smul, hu c, mul_comm]
  ·
    simp only [tyS_smul, RawChart.tyC, Sum.elim_inl, Sum.elim_inr]
    rw [hsg q, hE q, hlam'def]
    simp only
    rw [smul_add, smul_sub, Finset.smul_sum]
    have hs : ∀ c : I0, p.em ((Y.rawSelf p).ty (1 - g) q) α •
        (if (Y.rawSelf p).ty g c = (Y.rawSelf p).ty (1 - g) q then
          (Y.rawSelf p).sg1 ((Y.rawSelf p).u g c) ((Y.rawSelf p).u (1 - g) q) • tyS V.l (fun s => x s (Sum.inl c))
          else 0) =
        if (Y.rawSelf p).ty g c = (Y.rawSelf p).ty (1 - g) q then
          (Y.rawSelf p).sg1 ((Y.rawSelf p).u g c) ((Y.rawSelf p).u (1 - g) q) •
            (p.em ((Y.rawSelf p).ty g c) α • tyS V.l (fun s => x s (Sum.inl c))) else 0 := by
      intro c
      split_ifs with h
      · rw [h, smul_comm]
      · rw [smul_zero]
    rw [Finset.sum_congr rfl fun c _ => hs c]
    abel
end Formalism.L2.FormalSeriesBounds.OActSelf
