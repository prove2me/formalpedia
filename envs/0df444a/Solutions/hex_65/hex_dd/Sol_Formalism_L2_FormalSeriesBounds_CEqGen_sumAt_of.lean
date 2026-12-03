-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.CEqGen.sumAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T04:50:17.278332+00:00
-- url     : https://prove2.me/submissions/8ef5d945-18a3-455f-81d9-7d1c89c04d4c

import Definitions.hex_2d.hex_97.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqSum2
import Definitions.hex_52.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_SumAtOf
import Theorems.hex_d2.hex_5d.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_sumCvK
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5f.hex_a0.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_X
import Theorems.hex_0c.hex_a8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_add
import Theorems.hex_09.hex_f6.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_sum
import Theorems.hex_55.hex_fe.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqSum_coeff_subst_tyS
import Theorems.hex_8c.hex_d3.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqSum_hasSubst_unit
import Theorems.hex_d3.hex_be.Thm_Formalism_L2_FormalSeriesBounds_RowTiePCEqSum_subst_lin
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero
import Theorems.hex_57.hex_13.Thm_Formalism_L2_FormalSeriesBounds_intS_ps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.CEqGen
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
namespace Formalism.L2.FormalSeriesBounds.CEqGen
theorem _root_.solution {V : VF C} (X : RawChart C d I κ) (hA : AddM V X)
    (hlg0 : ∀ i, MvPowerSeries.constantCoeff (X.lg i) = 0)
    (hax : ∀ e : Fin 2 × κ →₀ ℕ, (∀ s ∈ e.support, s.1 ≠ 0) → MvPowerSeries.coeff e X.h = 0)
    (hexlg : ∀ i, MvPowerSeries.subst X.lg (X.ex i) = (MvPowerSeries.X i : MvPowerSeries κ C))
    (huI : ∀ g c i, V.Ge 0 (X.u g c i)) : SumAt V X := by
  intro g H S t ht
  have hl2 : 2 ≤ V.l := V.l_prime.two_le
  have ht0 : ∀ c, MvPowerSeries.constantCoeff (t c) = 0 := ht.1
  have htS := MvPowerSeries.hasSubst_of_constantCoeff_zero ht0
  have hmem : ∀ c, ∃ γ : κ → PowerSeries C, ∃ lam : JJ I g → PowerSeries C, IsCv V γ ∧ IsCv V lam ∧
      (∀ i, alongCv γ (X.lg i) =
        ∑ c' : I g, X.u g c' i • tyS V.l (fun s => S.cur c s (Sum.inl c'))) ∧
      ∀ q : JJ I g, tyS V.l (fun s => S.cur c s (Sum.inr q)) =
        lam q - alongCv γ (X.sg (X.u (1 - g) q)) +
          ∑ c' : I g, if X.ty g c' = X.ty (1 - g) q then
            X.sg1 (X.u g c') (X.u (1 - g) q) •
              tyS V.l (fun s => S.cur c s (Sum.inl c')) else 0 :=
    fun c => by
      obtain ⟨h, -, -⟩ := S.curve c
      exact h
  choose γ lam hγ hlam h1 h2 using hmem
  have be0 : ∀ c (q : JJ I g), S.cur c 0 (Sum.inr q) = 0 := fun c q => by
    obtain ⟨-, h0, -⟩ := S.curve c
    rw [h0]
    rfl
  have hc : ∀ c (a : ℕ → C) (μ : I g →₀ ℕ),
      MvPowerSeries.coeff μ (MvPowerSeries.subst (fun _ : Unit => t c) (tyS V.l a)) =
        ∑ s ∈ Finset.range (μ.degree + 1), a s * MvPowerSeries.coeff μ (t c ^ (V.l ^ s)) :=
    fun c a μ => coeff_subst_tyS hl2 (ht0 c) a μ
  have hC : ∀ x : I g, ∑ c, MvPowerSeries.subst (fun _ : Unit => t c) (tyS V.l (fun s => S.cur c s (Sum.inl x))) =
      MvPowerSeries.X x := by
    intro x
    ext μ
    rw [map_sum, MvPowerSeries.coeff_X]
    simp only [hc]
    rw [Finset.sum_comm]
    exact ht.2 x μ
  have hB : ∀ q : JJ I g, ∑ c, MvPowerSeries.subst (fun _ : Unit => t c) (tyS V.l (fun s => S.cur c s (Sum.inr q))) =
      -S.ze t q := by
    intro q
    ext μ
    rw [map_sum, map_neg]
    simp only [hc]
    rw [Finset.sum_comm]
    show _ = -(-(∑ s ∈ Finset.Icc 1 μ.degree, ∑ c : I g, S.be c s q * MvPowerSeries.coeff μ (t c ^ (V.l ^ s))))
    rw [neg_neg, show Finset.range (μ.degree + 1) = insert 0 (Finset.Icc 1 μ.degree) by ext s; simp; omega,
      Finset.sum_insert (by simp)]
    simp only [be0, zero_mul, Finset.sum_const_zero, zero_add]
    rfl
  set γt : I g → κ → MvPowerSeries (I g) C :=
    fun c i => MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X c : MvPowerSeries (I g) C)) (γ c i) with hγtd
  have hγt : ∀ c, IsCvK V (γt c) := fun c i =>
    ⟨constantCoeff_subst_zero (fun _ => MvPowerSeries.constantCoeff_X _) (hγ c i).1,
      IntS.subst (fun _ => MvPowerSeries.constantCoeff_X _) (fun _ => intS_X _) (intS_ps.2 (hγ c i).2)⟩
  have key1 : ∀ c (f : MvPowerSeries (κ) C), MvPowerSeries.subst (γt c) f =
      MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X c : MvPowerSeries (I g) C)) (alongCv (γ c) f) := by
    intro c f
    unfold alongCv
    rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => (hγ c i).1)
      (hasSubst_unit (MvPowerSeries.constantCoeff_X c))]
  have key2 : ∀ c (F : PowerSeries C), MvPowerSeries.subst t
      (MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X c : MvPowerSeries (I g) C)) F) =
      MvPowerSeries.subst (fun _ : Unit => t c) F := by
    intro c F
    rw [MvPowerSeries.subst_comp_subst_apply (hasSubst_unit (MvPowerSeries.constantCoeff_X c)) htS]
    congr 1
    funext _
    rw [MvPowerSeries.subst_X htS]
  have hlin : ∀ c (r : I g → C) (F : I g → PowerSeries C),
      MvPowerSeries.subst (fun _ : Unit => t c) (∑ c' : I g, r c' • F c') =
        ∑ c' : I g, r c' • MvPowerSeries.subst (fun _ : Unit => t c) (F c') :=
    fun c r F => subst_lin (hasSubst_unit (ht0 c)) _ r F
  obtain ⟨Γ, hΓ, hL, hSg⟩ := sumCvK X hA hlg0 hax Finset.univ γt hγt
  have hΓS := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => (hΓ i).1
  have hZ0 : ∀ j, MvPowerSeries.constantCoeff (MvPowerSeries.subst t (Γ j)) = 0 := fun j =>
    constantCoeff_subst_zero ht0 (hΓ j).1
  have hZS := MvPowerSeries.hasSubst_of_constantCoeff_zero hZ0
  have hsum : ∀ f : MvPowerSeries (κ) C, MvPowerSeries.subst (fun j => MvPowerSeries.subst t (Γ j)) f =
      MvPowerSeries.subst t (MvPowerSeries.subst Γ f) := fun f =>
    (MvPowerSeries.subst_comp_subst_apply hΓS htS f).symm
  have hpush : ∀ f : MvPowerSeries (κ) C, MvPowerSeries.subst t (∑ c, MvPowerSeries.subst (γt c) f) =
      ∑ c, MvPowerSeries.subst (fun _ : Unit => t c) (alongCv (γ c) f) := by
    intro f
    rw [← MvPowerSeries.coe_substAlgHom htS, map_sum, MvPowerSeries.coe_substAlgHom]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [key1, key2]
  have hlgZ : ∀ i, MvPowerSeries.subst (fun j => MvPowerSeries.subst t (Γ j)) (X.lg i) =
      ∑ c' : I g, X.u g c' i • (MvPowerSeries.X c' : MvPowerSeries (I g) C) := by
    intro i
    rw [hsum, hL i, hpush]
    simp only [h1, hlin]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ => ?_
    rw [← Finset.smul_sum, hC c']
  have hZ : ∀ i, MvPowerSeries.subst t (Γ i) = X.expG g i := by
    intro i
    have e1 : MvPowerSeries.subst (fun j => MvPowerSeries.subst t (Γ j))
        (MvPowerSeries.subst X.lg (X.ex i)) = MvPowerSeries.subst t (Γ i) := by
      rw [hexlg i, MvPowerSeries.subst_X hZS]
    rw [← e1, MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero hlg0) hZS]
    unfold RawChart.expG
    congr 1
    funext j
    exact hlgZ j
  refine ⟨Γ, fun i => (hΓ i).1, fun i => (hΓ i).2, hZ, fun q => ?_⟩
  set v := X.u (1 - g) q with hv
  have hvI : ∀ i, V.Ge 0 (v i) := fun i => huI (1 - g) q i
  refine ⟨(MvPowerSeries.subst Γ (X.sg v) - ∑ c, MvPowerSeries.subst (γt c) (X.sg v)) +
    ∑ c, MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X c : MvPowerSeries (I g) C)) (lam c q), ?_, ?_⟩
  · refine intS_add (hSg v hvI) (intS_sum _ fun c _ => ?_)
    exact IntS.subst (fun _ => MvPowerSeries.constantCoeff_X _) (fun _ => intS_X _) (intS_ps.2 (hlam c q).2)
  · have hexp : X.expG g = fun j => MvPowerSeries.subst t (Γ j) := by
      funext j
      exact (hZ j).symm
    have hA : ∀ c, MvPowerSeries.subst (fun _ : Unit => t c) (alongCv (γ c) (X.sg v)) =
        MvPowerSeries.subst (fun _ : Unit => t c) (lam c q) -
          MvPowerSeries.subst (fun _ : Unit => t c) (tyS V.l (fun s => S.cur c s (Sum.inr q))) +
          ∑ c' : I g, if X.ty g c' = X.ty (1 - g) q then
            X.sg1 (X.u g c') v •
              MvPowerSeries.subst (fun _ : Unit => t c) (tyS V.l (fun s => S.cur c s (Sum.inl c'))) else 0 := by
      intro c
      have e : alongCv (γ c) (X.sg v) = lam c q - tyS V.l (fun s => S.cur c s (Sum.inr q)) +
          ∑ c' : I g, if X.ty g c' = X.ty (1 - g) q then
            X.sg1 (X.u g c') v • tyS V.l (fun s => S.cur c s (Sum.inl c')) else 0 := by
        rw [h2 c q]
        ring
      rw [e, ← MvPowerSeries.coe_substAlgHom (hasSubst_unit (ht0 c)), map_add, map_sub, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun c' _ => ?_
      split_ifs
      · rw [map_smul]
      · rw [map_zero]
    have hAll : ∑ c, MvPowerSeries.subst (fun _ : Unit => t c) (alongCv (γ c) (X.sg v)) =
        S.ze t q + ∑ c, MvPowerSeries.subst (fun _ : Unit => t c) (lam c q) +
          ∑ c' : I g, if X.ty g c' = X.ty (1 - g) q then
            X.sg1 (X.u g c') v • (MvPowerSeries.X c' : MvPowerSeries (I g) C) else 0 := by
      simp only [hA]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hB q, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hx : ∀ c' : I g, (∑ c : I g, if X.ty g c' = X.ty (1 - g) q then
            X.sg1 (X.u g c') v •
              MvPowerSeries.subst (fun _ : Unit => t c) (tyS V.l (fun s => S.cur c s (Sum.inl c'))) else 0) =
          if X.ty g c' = X.ty (1 - g) q then
            X.sg1 (X.u g c') v • (MvPowerSeries.X c' : MvPowerSeries (I g) C) else 0 := by
        intro c'
        split_ifs
        · rw [← Finset.smul_sum, hC c']
        · exact Finset.sum_const_zero
      rw [Finset.sum_congr rfl fun c' _ => hx c']
      ring
    have hsplit : MvPowerSeries.subst t ((MvPowerSeries.subst Γ (X.sg v) -
        ∑ c, MvPowerSeries.subst (γt c) (X.sg v)) +
          ∑ c, MvPowerSeries.subst (fun _ : Unit => (MvPowerSeries.X c : MvPowerSeries (I g) C)) (lam c q)) =
        MvPowerSeries.subst t (MvPowerSeries.subst Γ (X.sg v)) -
          ∑ c, MvPowerSeries.subst (fun _ : Unit => t c) (alongCv (γ c) (X.sg v)) +
          ∑ c, MvPowerSeries.subst (fun _ : Unit => t c) (lam c q) := by
      rw [← hpush, ← MvPowerSeries.coe_substAlgHom htS, map_add, map_sub, map_sum, map_sum]
      simp only [MvPowerSeries.coe_substAlgHom, key2]
    rw [hexp, hsum, hsplit, hAll]
    ring
end Formalism.L2.FormalSeriesBounds.CEqGen
