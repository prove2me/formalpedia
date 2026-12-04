-- Prove2me | solution 1 for SameDiaZero.upSame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:57:17.510655+00:00
-- url     : https://prove2.me/submissions/4e16234b-1231-4fea-86e0-9635145b85cf

import Definitions.hex_2c.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_UpFSame
import Definitions.hex_00.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaConj
import Definitions.hex_06.hex_cd.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_HeckeRamifiedZeroOfMatchingsAndDu
import Definitions.hex_b1.hex_f7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_UpSame
import Theorems.hex_4d.hex_64.Thm_SameDiaZero_upSame_one
import Theorems.hex_10.hex_7a.Thm_CrossDiaZero_pr_congr
import Theorems.hex_e4.hex_71.Thm_CrossDiaZero_pr_tr
import Theorems.hex_cd.hex_82.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_diamond_lattice_transport
import Theorems.hex_1a.hex_e1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_is_translate_inverse
import Theorems.hex_6f.hex_71.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_mem_mul_lattice_iff
import Theorems.hex_bb.hex_6e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_rlv_mulLat_inv
import Theorems.hex_87.hex_1b.Thm_Formalism_L2_GlobalTheoryTheory_UnramifiedDiagonal_diaFun_same
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SameDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix CrossDiaZero
variable {D : D7} {u : D.what₂.Word}
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000
namespace SameDiaZero
theorem _root_.solution (T : Forms0 D u) : Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.UpDiaSame0F T := by
  intro v a k hk δ hδ c γd hγd κd hx
  set c2 := (D.fm u).dil 0 v a c with hc2
  have hLat := diamond_lattice_transport T v k δ hδ c c2 γd hγd κd hx
  have hInv : mulLat ((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) (Ld D u 0 (Nat.zero_le _) c) = Ld D u 0 (Nat.zero_le _) c2 := by
    rw [← hLat.2, rlv_mulLat_inv]
  have memInv : ∀ y ∈ Ld D u 0 (Nat.zero_le _) c, ((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ y ∈ Ld D u 0 (Nat.zero_le _) c2 := by
    intro y hy
    rw [← hLat.2, mem_mul_lattice_iff] at hy
    exact hy
  have memFwd : ∀ y ∈ Ld D u 0 (Nat.zero_le _) c2, (γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ y ∈ Ld D u 0 (Nat.zero_le _) c := by
    intro y hy
    rw [← hLat.2]
    exact ⟨y, hy, rfl⟩
  have eInvFwd : ∀ y : Fin (D.R.N 0) → D.host.E, ((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ ((γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ y) = y := by
    intro y
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  have eFwdInv : ∀ y : Fin (D.R.N 0) → D.host.E, (γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ y) = y := by
    intro y
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

  obtain ⟨m, hm⟩ := T.atT.res_surj v ((a⁻¹ : ((D.mem u).A.Fv v)ˣ) : (D.mem u).A.Fv v)
  have hmP : m ∉ T.atT.Pv v := by
    intro h
    rw [AtTTied.Pv, RingHom.mem_ker, hm] at h
    exact Units.ne_zero _ h
  have hkm : T.atT.res v (k : 𝓞 D.host.E) * T.atT.res v m = 1 := by
    rw [map_intCast, hk, hm, Units.mul_inv]
  have hmk : T.atT.res v m * T.atT.res v (k : 𝓞 D.host.E) = 1 := by
    rw [mul_comm]; exact hkm
  have hDFz : ∀ y : ↥(Ld D u 0 (Nat.zero_le _) c), (D.fm u).fv 0 v c2 (T.lv0.pr v c2 ⟨((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ y.1, memInv _ y.2⟩) =
      k • (D.fm u).fv 0 v c (T.lv0.pr v c y) :=
    fun y => Formalism.L2.GlobalTheoryTheory.UnramifiedDiagonal.diaFun_same T v k δ hδ c c2 γd κd hx y.1 y.2 (memInv _ y.2)

  choose zf hzf using fun x : {x : (D.fm u).lv 0 v c // (D.fm u).fv 0 v c x = 1} => T.lv0.pr_surj v c x.1
  have hz1 : ∀ x, (D.fm u).fv 0 v c (T.lv0.pr v c (zf x)) = 1 := fun x => by rw [hzf x]; exact x.2
  choose γ η κ h1 h2 h3 h4 h5 h6 using fun x => T.up_natural_level_zero v c (zf x) (hz1 x)

  let z2 : {x : (D.fm u).lv 0 v c // (D.fm u).fv 0 v c x = 1} → ↥(Ld D u 0 (Nat.zero_le _) c2) :=
    fun x => m • (⟨((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (zf x).1, memInv _ (zf x).2⟩ : ↥(Ld D u 0 (Nat.zero_le _) c2))
  have hz2 : ∀ x, (D.fm u).fv 0 v c2 (T.lv0.pr v c2 (z2 x)) = 1 := by
    intro x
    show (D.fm u).fv 0 v c2 (T.lv0.pr v c2 (m • (⟨((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (zf x).1, memInv _ (zf x).2⟩ :
      ↥(Ld D u 0 (Nat.zero_le _) c2)))) = 1
    rw [T.lv0.pr_smul, map_smul, hDFz (zf x), hz1 x, smul_eq_mul, zsmul_eq_mul, mul_one, hk, hm, Units.inv_mul]
  choose γ2 η2 κ2 g1 g2 g3 g4 g5 g6 using fun x => T.up_natural_level_zero v c2 (z2 x) (hz2 x)

  choose zl hzl using fun y : {y : (D.fm u).lv 0 v c2 // (D.fm u).fv 0 v c2 y = 1} => T.lv0.pr_surj v c2 y.1
  let w1 : {y : (D.fm u).lv 0 v c2 // (D.fm u).fv 0 v c2 y = 1} → ↥(Ld D u 0 (Nat.zero_le _) c) :=
    fun y => (k : 𝓞 D.host.E) • (⟨(γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (zl y).1, memFwd _ (zl y).2⟩ : ↥(Ld D u 0 (Nat.zero_le _) c))
  have hinvf : ∀ y, (D.fm u).fv 0 v c (T.lv0.pr v c (w1 y)) = 1 := by
    intro y
    have e := hDFz ⟨(γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (zl y).1, memFwd _ (zl y).2⟩
    rw [pr_congr T v c2 ⟨_, memInv _ (memFwd _ (zl y).2)⟩ (zl y) (eInvFwd _), hzl y, y.2] at e
    show (D.fm u).fv 0 v c (T.lv0.pr v c ((k : 𝓞 D.host.E) •
      (⟨(γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (zl y).1, memFwd _ (zl y).2⟩ : ↥(Ld D u 0 (Nat.zero_le _) c)))) = 1
    rw [T.lv0.pr_smul, map_smul, smul_eq_mul, map_intCast, ← zsmul_eq_mul]
    exact e.symm
  let σ : {x : (D.fm u).lv 0 v c // (D.fm u).fv 0 v c x = 1} ≃
      {y : (D.fm u).lv 0 v c2 // (D.fm u).fv 0 v c2 y = 1} :=
    { toFun := fun x => ⟨T.lv0.pr v c2 (z2 x), hz2 x⟩
      invFun := fun y => ⟨T.lv0.pr v c (w1 y), hinvf y⟩
      left_inv := by
        intro x
        apply Subtype.ext
        have hm1 : (γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (z2 x).1 ∈ Ld D u 0 (Nat.zero_le _) c := memFwd _ (z2 x).2
        have e1 := pr_tr T v c2 c (γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) hLat.2 (zl ⟨T.lv0.pr v c2 (z2 x), hz2 x⟩) (z2 x) (hzl _)
          (memFwd _ (zl _).2) hm1
        have e2 : (γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (z2 x).1 = (m • zf x).1 := by
          show (γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (m • (((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (zf x).1)) = m • (zf x).1
          rw [Matrix.mulVec_smul, eFwdInv]
        show T.lv0.pr v c ((k : 𝓞 D.host.E) • (⟨(γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (zl ⟨T.lv0.pr v c2 (z2 x), hz2 x⟩).1,
          memFwd _ (zl _).2⟩ : ↥(Ld D u 0 (Nat.zero_le _) c))) = x.1
        rw [T.lv0.pr_smul, e1, pr_congr T v c ⟨_, hm1⟩ (m • zf x) e2, T.lv0.pr_smul, hzf x, smul_smul, hkm,
          one_smul]
      right_inv := by
        intro y
        apply Subtype.ext
        have hm1 : ((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (w1 y).1 ∈ Ld D u 0 (Nat.zero_le _) c2 := memInv _ (w1 y).2
        have e1 := pr_tr T v c c2 ((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) hInv (zf ⟨T.lv0.pr v c (w1 y), hinvf y⟩) (w1 y) (hzf _)
          (memInv _ (zf _).2) hm1
        have e2 : ((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (w1 y).1 = ((k : 𝓞 D.host.E) • zl y).1 := by
          show ((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ ((k : 𝓞 D.host.E) • ((γd : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (zl y).1)) = (k : 𝓞 D.host.E) • (zl y).1
          rw [Matrix.mulVec_smul, eInvFwd]
        show T.lv0.pr v c2 (m • (⟨((γd⁻¹ : GL (Fin (D.R.N 0)) D.host.E) : Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) D.host.E) *ᵥ (zf ⟨T.lv0.pr v c (w1 y), hinvf y⟩).1,
          memInv _ (zf _).2⟩ : ↥(Ld D u 0 (Nat.zero_le _) c2))) = y.1
        rw [T.lv0.pr_smul, e1, pr_congr T v c2 ⟨_, hm1⟩ ((k : 𝓞 D.host.E) • zl y) e2, T.lv0.pr_smul, hzl y,
          smul_smul, hmk, one_smul] }
  refine ⟨σ, η, fun y => η2 (σ.symm y), ?_, ?_, ?_⟩
  · intro x
    have hmv : IsUpMvF T v c (T.lv0.pr v c (zf x)) (η x) :=
      ⟨γ x, κ x, h1 x, h2 x, fun h => by
        funext s
        rw [h6 x h s _ (is_translate_inverse T (γ x) s), Units.val_inv_eq_inv_val]
        rfl⟩
    rw [hzf x] at hmv
    exact hmv
  · intro y
    have hmv : IsUpMvF T v c2 (T.lv0.pr v c2 (z2 (σ.symm y))) (η2 (σ.symm y)) :=
      ⟨γ2 _, κ2 _, g1 _, g2 _, fun h => by
        funext s
        rw [g6 _ h s _ (is_translate_inverse T (γ2 _) s), Units.val_inv_eq_inv_val]
        rfl⟩
    have e : T.lv0.pr v c2 (z2 (σ.symm y)) = y.1 := congrArg Subtype.val (σ.apply_symm_apply y)
    rw [e] at hmv
    exact hmv
  · intro x
    show (η2 (σ.symm (σ x))).1⁻¹ * κd.1 * (δ.1⁻¹ * (η x).1 * δ.1) ∈ T.cls0.lev.U
    rw [σ.symm_apply_apply]
    exact upSame_one T v a k hk δ hδ c c2 γd hγd κd hx _ _ (zf x).1 (zf x).2 m hmP (γ x) (γ2 x) (η x) (η2 x)
      (κ x) (κ2 x) (h1 x) (h2 x) (h3 x) (h4 x) (h5 x) (g1 x) (g2 x) (g3 x) (g4 x) (g5 x)
end SameDiaZero
