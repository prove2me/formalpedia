-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_proof_ca64482b01d4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:07:01.789117+00:00
-- url     : https://prove2.me/submissions/ec443140-9e55-4017-a99a-bce5b21fcf3b

import Mathlib
import Definitions.hex_dc.hex_3e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SectionCountDropFiltStepSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Theorems.hex_46.hex_7d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_eq_zero_of_toH0_eq_zero_degree_zero_3b099e58c9e4
import Theorems.hex_e0.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_secs_iff__9b1e0b2474f7
import Theorems.hex_2f.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_exists_chart_0fd1b1b81b12
import Theorems.hex_cf.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mem_chart_of_mul_mem_d8ce53bab3cd
import Theorems.hex_41.hex_61.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_mul_mem_chart_90789ba19376

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.SectionCount GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
theorem _root_.solution : _root_.GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step.Statement.{u, w} := by
  classical
  intro S _ Ω _ _ N x Q J₁ pp g e hJh hJ hg hpp
  set F₁ : SubSystem S x Ω := Q.twist (twistSys S x (-(e : ℤ))) with hF₁
  set F₂ : SubSystem S x Ω := F₁.twist (idealSys x pp) with hF₂
  set V := (Q.twist (idealSys x (J₁ ⊔ Ideal.span {g}))).secs with hV
  have hsub : ∀ (J : Ideal (Poly S N)) (I : Chart x),
      (Q.twist (idealSys x J)).sub I = idealMod J I * Q.sub I :=
    fun J I ↦ SubSystem.twist_sub_eq_mul_of_line _ _ I
  have hF₁s : ∀ I, F₁.sub I = twistMod S x (-(e : ℤ)) I * Q.sub I :=
    fun I ↦ SubSystem.twist_sub_eq_mul_of_line _ _ I
  have hF₂s : ∀ I, F₂.sub I = idealMod pp I * (twistMod S x (-(e : ℤ)) I * Q.sub I) := fun I ↦ by
    rw [hF₂, SubSystem.twist_sub_eq_mul_of_line, hF₁s]; rfl
  have hE : ∀ s ∈ V, ∀ I : Chart x,
      ∃ y ∈ F₁.sub I, s - aeval x g * y ∈ (Q.twist (idealSys x J₁)).sub I := by
    intro s hs I
    obtain ⟨i, hi⟩ := I.2.1
    have hsI := mem_secs_iff'.mp hs I
    rw [hsub] at hsI
    rw [hF₁s, hsub]
    exact exists_chart hJh hg I hi _ hsI
  have hU : ∀ I (y : Ω), y ∈ F₁.sub I → aeval x g * y ∈ (Q.twist (idealSys x J₁)).sub I →
      y ∈ F₂.sub I := by
    intro I y hy hgy
    obtain ⟨i, hi⟩ := I.2.1
    obtain ⟨Q', hQ'⟩ := Q.invertible I
    rw [hF₁s] at hy
    rw [hsub] at hgy
    rw [hF₂s]
    exact mem_chart_of_mul_mem hJ hpp hg I hi _ Q' hQ' hy hgy
  have hC : ∀ I (y : Ω), y ∈ F₂.sub I → aeval x g * y ∈ (Q.twist (idealSys x J₁)).sub I := by
    intro I y hy
    obtain ⟨i, hi⟩ := I.2.1
    rw [hF₂s] at hy
    rw [hsub]
    exact mul_mem_chart hpp hg I hi _ hy
  let yc : V → ∀ I, F₁.sub I := fun s I ↦ ⟨(hE s s.2 I).choose, (hE s s.2 I).choose_spec.1⟩
  have hyc : ∀ (s : V) I, (s : Ω) - aeval x g * (yc s I : Ω) ∈ (Q.twist (idealSys x J₁)).sub I :=
    fun s I ↦ (hE s s.2 I).choose_spec.2
  have hcls : ∀ I (y y' : F₁.sub I),
      aeval x g * ((y : Ω) - y') ∈ (Q.twist (idealSys x J₁)).sub I →
      (Submodule.Quotient.mk y : F₁.sub I ⧸ SubSystem.quotSub F₁ F₂ I) = Submodule.Quotient.mk y' := by
    intro I y y' h
    rw [Submodule.Quotient.eq]
    exact hU I _ (y - y').2 h
  let v : V → ∀ I, F₁.sub I ⧸ SubSystem.quotSub F₁ F₂ I := fun s I ↦ Submodule.Quotient.mk (yc s I)
  have hcompat : ∀ s I J h, SubSystem.quotRes F₁ F₂ I J h (v s I) = v s J := by
    intro s I J h
    refine hcls J _ _ ?_
    have h1 := sub_mem (hyc s J) ((Q.twist (idealSys x J₁)).mono I J h _ (hyc s I))
    change aeval x g * ((yc s I : Ω) - (yc s J : Ω)) ∈ _
    convert h1 using 1
    ring
  have hcoc : ∀ s, Cech.d (fun I ↦ F₁.sub I ⧸ SubSystem.quotSub F₁ F₂ I) (SubSystem.quotRes F₁ F₂) 0
      (fun I ↦ v s I.1) = 0 := fun s ↦ Cech.d_zero_of_compat _ (hcompat s)
  let ψ : V →ₗ[S] LinearMap.ker
      (Cech.d (fun I ↦ F₁.sub I ⧸ SubSystem.quotSub F₁ F₂ I) (SubSystem.quotRes F₁ F₂) 0) :=
    { toFun := fun s ↦ ⟨fun I ↦ v s I.1, hcoc s⟩
      map_add' := fun s t ↦ by
        apply Subtype.ext
        funext I
        change v (s + t) I.1 = v s I.1 + v t I.1
        rw [← Submodule.Quotient.mk_add]
        refine hcls I.1 _ _ ?_
        have h1 := sub_mem (add_mem (hyc s I.1) (hyc t I.1)) (hyc (s + t) I.1)
        convert h1 using 1
        simp only [Submodule.coe_add]
        ring
      map_smul' := fun c s ↦ by
        apply Subtype.ext
        funext I
        change v (c • s) I.1 = c • v s I.1
        rw [← Submodule.Quotient.mk_smul]
        refine hcls I.1 _ _ ?_
        have h1 := sub_mem (Submodule.smul_of_tower_mem _ c (hyc s I.1)) (hyc (c • s) I.1)
        convert h1 using 1
        simp only [Submodule.coe_smul, Submodule.coe_smul_of_tower, Algebra.smul_def]
        ring }
  refine ⟨toH0.comp ψ, fun s hs ↦ ?_⟩
  have hs := eq_zero_of_toH0_eq_zero_degree_zero (ψ s) hs
  have hzero : ∀ I : Cech.Idx (support x) 0, (yc s I.1 : Ω) ∈ F₂.sub I.1 := by
    intro I
    have h1 : v s I.1 = 0 := congrFun hs I
    exact (Submodule.Quotient.mk_eq_zero (SubSystem.quotSub F₁ F₂ I.1)).mp h1
  refine mem_secs_iff'.mpr fun J ↦ ?_
  obtain ⟨j, hj⟩ := J.2.1
  let K : Chart x := ⟨{j}, Finset.singleton_nonempty j, Finset.singleton_subset_iff.mpr (J.2.2 hj)⟩
  have hK : (s : Ω) ∈ (Q.twist (idealSys x J₁)).sub K := by
    have h1 := add_mem (hyc s K) (hC K _ (hzero ⟨K, Finset.card_singleton j⟩))
    rwa [sub_add_cancel] at h1
  exact (Q.twist (idealSys x J₁)).mono K J (Finset.singleton_subset_iff.mpr hj) _ hK
end GroundTheory.Heights₂.Heights.Kleiman.SectionCount.Drop.Filt.Step
