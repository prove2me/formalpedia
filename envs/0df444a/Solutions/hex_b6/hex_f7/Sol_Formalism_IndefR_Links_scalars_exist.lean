-- Prove2me | solution 1 for Formalism.IndefR.Links.scalars_exist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T22:51:24.057512+00:00
-- url     : https://prove2.me/submissions/0d97d138-0ef7-4e22-a16d-41551335480d

import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_df.hex_26.Def_Formalism_LocalToGlobal_IndefiniteReal_WeakCharacterisationWithError
import Theorems.hex_53.hex_de.Thm_Formalism_IndefR_Links_RealDat3_base_eigenvalue_unique
import Theorems.hex_ee.hex_66.Thm_Formalism_IndefR_Links_RealDat3_eigOff_unique
import Theorems.hex_85.hex_f0.Thm_Formalism_IndefR_Links_RealDat3_partAt_updS
import Theorems.hex_f9.hex_cd.Thm_Formalism_IndefR_Links_RealDat3_sim_updS
import Theorems.hex_e6.hex_8e.Thm_Formalism_IndefR_Links_RealDat3_zs_updS
import Theorems.hex_12.hex_1c.Thm_Formalism_IndefR_Links_RealDat_base_eigenvalue_unique
import Theorems.hex_e6.hex_5f.Thm_Formalism_IndefR_Links_RealDat_eigOff_unique
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face3 D A3}
open Classical
namespace Formalism.IndefR.Links
theorem _root_.solution (R : RealDat3 D A3 Ks) : ∃ kap lam, (R.updS kap lam).IsScal F := by

  have hcan : ∀ {N : Type} [AddCommGroup N] [Module ℂ N] {a b : ℂ} {x : N}, x ≠ 0 → a • x = b • x → a = b := by
    intro N _ _ a b x hx h
    by_contra hne
    apply hx
    have hne' : a - b ≠ 0 := sub_ne_zero.mpr hne
    have h0 : (a - b) • x = 0 := by rw [sub_smul, h, sub_self]
    calc x = (a - b)⁻¹ • ((a - b) • x) := by rw [smul_smul, inv_mul_cancel₀ hne', one_smul]
      _ = 0 := by rw [h0, smul_zero]

  obtain ⟨lam, hlam⟩ : ∃ lam : Fin D.R.m → T → A3.fam3.base3.Ix → InfinitePlace D.what₂.LL → ℝ,
      ∀ i t p v, lam i t p v =
        if v = A3.A.v0 then
          (if h : ∃ l, R.Eig0 i t p l then h.choose else Real.exp ((F.Zsc (R.toCx3 F).zs).l6m i))
        else
          (if h : ∃ l, R.EigOff F i p v l then h.choose else Real.exp ((F.Zsc (R.toCx3 F).zs).l6m i)) :=
    ⟨_, fun _ _ _ _ => rfl⟩

  obtain ⟨kap, hkap⟩ : ∃ kap : ℝ, ∀ κ : ℝ,
      Lift.IsKap D.R.m (fun t => R.Th t ∘ₗ LinearMap.adjoint (R.Th t)) R.EEp3 (R.updS 0 lam).lamN κ →
      (∃ t p, R.EEp3 p ≠ ⊥ ∧ ∏ j ∈ Finset.Icc 1 D.R.m, (R.updS 0 lam).lamN t j p ≠ 0) → kap = κ := by
    by_cases hex : ∃ κ : ℝ,
        Lift.IsKap D.R.m (fun t => R.Th t ∘ₗ LinearMap.adjoint (R.Th t)) R.EEp3 (R.updS 0 lam).lamN κ ∧
        (∃ t p, R.EEp3 p ≠ ⊥ ∧ ∏ j ∈ Finset.Icc 1 D.R.m, (R.updS 0 lam).lamN t j p ≠ 0)
    · obtain ⟨κ0, hk0, -⟩ := hex
      refine ⟨κ0, fun κ hk hnd => ?_⟩
      obtain ⟨t, p, hE, hP⟩ := hnd
      obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hE
      have e := hcan hx0 ((hk0 t p x hx).symm.trans (hk t p x hx))
      have e' : κ0 * ∏ j ∈ Finset.Icc 1 D.R.m, (R.updS 0 lam).lamN t j p =
          κ * ∏ j ∈ Finset.Icc 1 D.R.m, (R.updS 0 lam).lamN t j p := by exact_mod_cast e
      exact mul_right_cancel₀ hP e'
    · exact ⟨0, fun κ hk hnd => absurd ⟨κ, hk, hnd⟩ hex⟩
  refine ⟨kap, lam, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i t p l hb hl
    have hE : R.Eig0 i t p l := ⟨hb, hl⟩
    show lam i t p A3.A.v0 = l
    rw [hlam, if_pos rfl, dif_pos ⟨l, hE⟩]
    exact RealDat3.base_eigenvalue_unique (R := R) _ _ (Exists.choose_spec _) hE
  · intro κ hk hnd
    exact hkap κ hk hnd
  · intro i p v l hv hP hS
    have hPX : PartX F.cr (R.toCx3 F) false i p v := (RealDat3.partAt_updS kap lam i p v).1 hP
    have hSX : SimX F.cr (R.toCx3 F) false i p v l := (RealDat3.sim_updS kap lam i p v l).1 hS
    have hE : R.EigOff F i p v l := ⟨hPX, hSX⟩
    show lam i A3.A.μ0 p v = l
    rw [hlam, if_neg hv, dif_pos ⟨l, hE⟩]
    exact RealDat3.eigOff_unique (R := R) _ _ (Exists.choose_spec _) hE
  · intro i t p hb
    show lam i t p A3.A.v0 = Real.exp ((F.Zsc ((R.updS kap lam).toCx3 F).zs).l6m i)
    rw [RealDat3.zs_updS, hlam, if_pos rfl, dif_neg]
    rintro ⟨l, hl⟩
    exact hl.1 hb
  · intro i p v hv hnP
    show lam i A3.A.μ0 p v = Real.exp ((F.Zsc ((R.updS kap lam).toCx3 F).zs).l6m i)
    rw [RealDat3.zs_updS, hlam, if_neg hv, dif_neg]
    rintro ⟨l, hl⟩
    exact hnP ((RealDat3.partAt_updS kap lam i p v).2 hl.1)
  · intro i t p v hv
    show lam i t p v = lam i A3.A.μ0 p v
    rw [hlam, hlam, if_neg hv, if_neg hv]
end Formalism.IndefR.Links
