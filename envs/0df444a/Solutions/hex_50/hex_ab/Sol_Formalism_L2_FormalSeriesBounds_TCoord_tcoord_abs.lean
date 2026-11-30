-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.TCoord.tcoord_abs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:19:37.556273+00:00
-- url     : https://prove2.me/submissions/f9864120-9b5d-40b5-bfe5-3415ce94b78d

import Definitions.hex_66.hex_7a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValL
import Definitions.hex_5b.hex_bf.Def_Formalism_LocalToGlobal_CharacterGerms_UncurryLogConstantCoeff
import Definitions.hex_c3.hex_3d.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieP_TCoord
import Theorems.hex_df.hex_bb.Thm_Formalism_BaseCaseIdentities_HasWt_sum
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_fc.hex_59.Thm_Formalism_BaseCaseIdentities_OrdGE_sum
import Theorems.hex_a8.hex_a8.Thm_Formalism_L2_FormalSeriesBounds_AbstractGermZero_one_group
import Theorems.hex_36.hex_28.Thm_Formalism_L2_FormalSeriesBounds_FormalGermZero_intS_X
import Theorems.hex_82.hex_79.Thm_Formalism_L2_FormalSeriesBounds_InL_sum
import Theorems.hex_a3.hex_ad.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul_int
import Theorems.hex_2c.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_sum
import Theorems.hex_f0.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_X
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst
import Theorems.hex_6c.hex_46.Thm_Formalism_L2_FormalSeriesBounds_constantCoeff_subst_zero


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
open Formalism.L2.FormalSeriesBounds.TCoord
open Formalism.IncomingBounds FormalGermZero GeneralGermZero
variable {C : Type} [Field C] {κ : Type} [Fintype κ]
namespace Formalism.L2.FormalSeriesBounds.TCoord
theorem _root_.solution {V : VF C} {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] (X : RawChart C d I κ) (g : Fin 2)
    (w : κ → I g → C) (hwI : ∀ x c, V.Ge 0 (w x c))
    (hw : ∀ c c' : I g, ∑ x, X.u g c x * w x c' = if c = c' then 1 else 0)
    (tan : I g → I g → C) (hun : V.v (Matrix.of tan).det = 0)
    (P : κ → MvPowerSeries (I g) C) (hP0 : ∀ j, MvPowerSeries.constantCoeff (P j) = 0) (hPI : ∀ j, IntS V (P j))
    (hPlin : ∀ j c, MvPowerSeries.coeff (Finsupp.single c 1) (P j) = ∑ c', X.u g c' j * tan c c')
    (t : I g → MvPowerSeries (I g) C) (ht0 : ∀ c, MvPowerSeries.constantCoeff (t c) = 0)
    (hPt : ∀ j, MvPowerSeries.subst t (P j) =
      MvPowerSeries.subst (fun i => ∑ c', X.u g c' i • (MvPowerSeries.X c' : MvPowerSeries (I g) C)) (X.ex j))
    (c : I g) :
    ∃ T : MvPowerSeries κ C, IntS V T ∧ MvPowerSeries.constantCoeff T = 0 ∧
      MvPowerSeries.subst (fun x => X.expPt g x) T = upG g (t c) := by

  set E : κ → MvPowerSeries (I g) C := fun j =>
    MvPowerSeries.subst (fun i => ∑ c', X.u g c' i • (MvPowerSeries.X c' : MvPowerSeries (I g) C)) (X.ex j) with hE
  have hE0 : ∀ j, MvPowerSeries.constantCoeff (E j) = 0 := fun j => by
    rw [hE]; simp only; rw [← hPt j]; exact constantCoeff_subst_zero ht0 (hP0 j)
  have hlin0 : ∀ i : κ, MvPowerSeries.constantCoeff
      (∑ c', X.u g c' i • (MvPowerSeries.X c' : MvPowerSeries (I g) C)) = 0 := fun i => by
    rw [map_sum]
    exact Finset.sum_eq_zero fun c' _ => by
      rw [MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_X, smul_zero]
  have hXg : MvPowerSeries.HasSubst
      (fun x : I g => (MvPowerSeries.X (⟨g, x⟩ : WV I) : MvPowerSeries (WV I) C)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun x => MvPowerSeries.constantCoeff_X _
  have hupE : ∀ j, X.expPt g j = upG g (E j) := by
    intro j
    show _ = MvPowerSeries.subst (fun x : I g => (MvPowerSeries.X (⟨g, x⟩ : WV I) : MvPowerSeries (WV I) C)) (E j)
    rw [hE]
    simp only
    rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero hlin0) hXg]
    unfold RawChart.expPt
    congr 1
    funext i
    rw [← MvPowerSeries.coe_substAlgHom hXg, map_sum]
    simp only [map_smul, MvPowerSeries.coe_substAlgHom hXg, MvPowerSeries.subst_X hXg]

  set φ : I g → MvPowerSeries (I g) C := fun k => ∑ j, w j k • P j with hφ
  set t₂ : I g → MvPowerSeries (I g) C := fun k => ∑ j, w j k • E j with ht₂
  have hφ0 : ∀ k, MvPowerSeries.constantCoeff (φ k) = 0 := fun k => by
    rw [hφ]; simp only; rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [MvPowerSeries.constantCoeff_smul, hP0 j, smul_zero]
  have ht₂0 : ∀ k, MvPowerSeries.constantCoeff (t₂ k) = 0 := fun k => by
    rw [ht₂]; simp only; rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [MvPowerSeries.constantCoeff_smul, hE0 j, smul_zero]
  have hφI : ∀ k, IntS V (φ k) := fun k μ => by
    rw [hφ]; simp only; rw [map_sum]
    exact VF.Ge.sum fun j _ => by rw [MvPowerSeries.coeff_smul]; exact (hwI j k).mul_int (hPI j μ)
  have hL : (Matrix.of fun k c : I g => MvPowerSeries.coeff (Finsupp.single c 1) (φ k)) = (Matrix.of tan).transpose := by
    ext k c
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, hφ]
    simp only
    rw [map_sum]
    simp only [MvPowerSeries.coeff_smul, hPlin]
    have e : ∑ j, w j k * ∑ c', X.u g c' j * tan c c' = ∑ c', tan c c' * ∑ j, X.u g c' j * w j k := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    simp only [hw, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hts := MvPowerSeries.hasSubst_of_constantCoeff_zero ht0
  have ht₂s := MvPowerSeries.hasSubst_of_constantCoeff_zero ht₂0
  have heq : ∀ k, MvPowerSeries.subst t (φ k) = MvPowerSeries.subst t₂ (MvPowerSeries.X k : MvPowerSeries (I g) C) := by
    intro k
    rw [MvPowerSeries.subst_X ht₂s, hφ, ht₂]
    simp only
    rw [← MvPowerSeries.coe_substAlgHom hts, map_sum]
    simp only [map_smul, MvPowerSeries.coe_substAlgHom hts, hPt]
    rfl
  obtain ⟨h, hh0, hhI, hth⟩ := AbstractGermZero.one_group V t t₂ φ (fun k => MvPowerSeries.X k) ht₂0 ht0 hφ0 hφI
    (by rw [hL, Matrix.det_transpose]; exact hun) (fun k => MvPowerSeries.constantCoeff_X k) (fun k => intS_X k) heq

  set ℓ : I g → MvPowerSeries κ C := fun k => ∑ j, w j k • (MvPowerSeries.X j : MvPowerSeries κ C) with hℓ
  have hℓ0 : ∀ k, MvPowerSeries.constantCoeff (ℓ k) = 0 := fun k => by
    rw [hℓ]; simp only; rw [map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [MvPowerSeries.constantCoeff_smul, MvPowerSeries.constantCoeff_X, smul_zero]
  have hℓI : ∀ k, IntS V (ℓ k) := fun k μ => by
    rw [hℓ]; simp only; rw [map_sum]
    exact VF.Ge.sum fun j _ => by rw [MvPowerSeries.coeff_smul]; exact (hwI j k).mul_int (intS_X j μ)
  have hpt0 : ∀ x, MvPowerSeries.constantCoeff (X.expPt g x) = 0 := fun x => by
    rw [hupE x]
    exact constantCoeff_subst_zero (fun _ => MvPowerSeries.constantCoeff_X _) (hE0 x)
  have hpts := MvPowerSeries.hasSubst_of_constantCoeff_zero hpt0
  refine ⟨MvPowerSeries.subst ℓ (h c), IntS.subst hℓ0 hℓI (hhI c), constantCoeff_subst_zero hℓ0 (hh0 c), ?_⟩
  rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero hℓ0) hpts, hth c]
  show _ = MvPowerSeries.subst (fun x : I g => (MvPowerSeries.X (⟨g, x⟩ : WV I) : MvPowerSeries (WV I) C))
    (MvPowerSeries.subst t₂ (h c))
  rw [MvPowerSeries.subst_comp_subst_apply ht₂s hXg]
  congr 1
  funext k
  rw [hℓ, ht₂]
  simp only
  rw [← MvPowerSeries.coe_substAlgHom hpts, map_sum, ← MvPowerSeries.coe_substAlgHom hXg, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, map_smul, MvPowerSeries.coe_substAlgHom hpts, MvPowerSeries.subst_X hpts,
    MvPowerSeries.coe_substAlgHom hXg, hupE j]
  rfl
end Formalism.L2.FormalSeriesBounds.TCoord
