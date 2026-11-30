-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_KHTheoremS_devissage_fcbba29e6e8f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:12:24.61988+00:00
-- url     : https://prove2.me/submissions/6c0e77bf-3c26-44e8-8471-4767b018ebef

import Mathlib
import Definitions.hex_ac.hex_81.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgCechSt
import Definitions.hex_3a.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgSFreeSt
import Definitions.hex_54.hex_bd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AlgFiltSt
import Definitions.hex_a1.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_CechHcSubsingletonOfBij
import Definitions.hex_a5.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGradedSubquot
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_fa.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PKHTheoremSAux
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_b4.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenSESStep_proof_3e1de966b9e3
import Theorems.hex_76.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_proof_09a1a8e80479
import Theorems.hex_49.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GradedSubquot_proof_ddca209f5ba6
import Theorems.hex_d4.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1GenerationDevissage_proof_680543fabc4b
import Theorems.hex_63.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_isMGraded_shift_8de855010c1d
import Theorems.hex_c6.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_H1VanishingDevissage_proof_a93c73148448
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_97.hex_22.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_QuotPartGraded_proof_5074117096db
import Theorems.hex_13.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isMGraded_punit_4e0d05a18e96
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.HilbertSamuel
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
theorem _root_.solution (hPF : KH.PrimeFiltStatement) (hS : IsNoetherianRing S)
    (C : ∀ (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
      [IsScalarTower S (MRingOver S ι) M], ((K → ℤ) → Submodule S M) → Prop)
    (h0 : C PUnit (fun _ => ⊥))
    (hext : ∀ (M' : Type) [AddCommGroup M'] [Module (MRingOver S ι) M'] [Module S M']
      [IsScalarTower S (MRingOver S ι) M'] (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M]
      [IsScalarTower S (MRingOver S ι) M] (M'' : Type) [AddCommGroup M''] [Module (MRingOver S ι) M'']
      [Module S M''] [IsScalarTower S (MRingOver S ι) M'']
      (𝓜' : (K → ℤ) → Submodule S M') (𝓜 : (K → ℤ) → Submodule S M) (𝓜'' : (K → ℤ) → Submodule S M'')
      (g : M' →ₗ[MRingOver S ι] M) (h : M →ₗ[MRingOver S ι] M''),
      KH.IsMGraded S ι 𝓜' → KH.IsMGraded S ι 𝓜 → KH.IsMGraded S ι 𝓜'' →
      KH.IsMGradedMap S ι 𝓜' 𝓜 g → KH.IsMGradedMap S ι 𝓜 𝓜'' h →
      Function.Injective g → Function.Surjective h → LinearMap.range g = LinearMap.ker h →
      C M' 𝓜' → C M'' 𝓜'' → C M 𝓜)
    (hq : ∀ 𝔭 : Ideal (MRingOver S ι), 𝔭.IsPrime → IsMultiHomogIdeal 𝔭 → ∀ e : K → ℤ,
      C (MRingOver S ι ⧸ 𝔭) (fun d => KH.quotPart S 𝔭 (d + e)))
    (M : Type) [AddCommGroup M] [Module (MRingOver S ι) M] [Module S M] [IsScalarTower S (MRingOver S ι) M]
    (𝓜 : (K → ℤ) → Submodule S M) (hfin : Module.Finite (MRingOver S ι) M) (hgr : KH.IsMGraded S ι 𝓜) :
    C M 𝓜 := by

  have hiso : ∀ (A : Type) [AddCommGroup A] [Module (MRingOver S ι) A] [Module S A]
      [IsScalarTower S (MRingOver S ι) A] (B : Type) [AddCommGroup B] [Module (MRingOver S ι) B] [Module S B]
      [IsScalarTower S (MRingOver S ι) B] (𝓐 : (K → ℤ) → Submodule S A) (𝓑 : (K → ℤ) → Submodule S B)
      (g : A →ₗ[MRingOver S ι] B), KH.IsMGraded S ι 𝓐 → KH.IsMGraded S ι 𝓑 → KH.IsMGradedMap S ι 𝓐 𝓑 g →
      Function.Injective g → Function.Surjective g → C A 𝓐 → C B 𝓑 := by
    intro A _ _ _ _ B _ _ _ _ 𝓐 𝓑 g hA hB hg hinj hsurj hC
    refine hext A B PUnit 𝓐 𝓑 (fun _ => ⊥) g 0 hA hB GroundTheory.Heights₂.Heights.HilbertSamuel.isMGraded_punit hg
      (fun _ _ _ => Submodule.zero_mem _) hinj (fun _ => ⟨0, Subsingleton.elim _ _⟩) ?_ hC h0
    rw [LinearMap.range_eq_top.2 hsurj, LinearMap.ker_zero]
  obtain ⟨r, m, c, 𝔭, hm, h𝔭, hcol, hspan⟩ := hPF S K ι M 𝓜 hS hfin hgr
  let G : ℕ → Set M := fun j => m '' {l | (l : ℕ) < j}
  let F : ℕ → Submodule (MRingOver S ι) M := fun j => Submodule.span _ (G j)
  have hGh : ∀ j, ∀ x ∈ G j, ∃ c', x ∈ 𝓜 c' := by
    rintro j _ ⟨l, -, rfl⟩
    exact ⟨c l, hm l⟩
  have hFmono : ∀ {i j : ℕ}, i ≤ j → F i ≤ F j := fun hij =>
    Submodule.span_mono (Set.image_mono fun l (hl : (l : ℕ) < _) => lt_of_lt_of_le hl hij)
  have hgrF : ∀ j, KH.IsMGraded S ι (subGrading 𝓜 (F j)) := fun j =>
    (GradedSubquot.proof S K ι M 𝓜 (G j) (G j) hgr (hGh j) (hGh j) le_rfl).1
  have key : ∀ j ≤ r, C (F j) (subGrading 𝓜 (F j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hF0 : F 0 = ⊥ := by simp [F, G]
      refine hiso PUnit (F 0) _ _ 0 GroundTheory.Heights₂.Heights.HilbertSamuel.isMGraded_punit (hgrF 0)
        (fun _ _ _ => Submodule.zero_mem _) (fun _ _ _ => Subsingleton.elim _ _) (fun y => ⟨0, ?_⟩) h0
      have hy : (y : M) ∈ (⊥ : Submodule (MRingOver S ι) M) := by
        rw [← hF0]
        exact y.2
      exact (Subtype.ext ((Submodule.mem_bot _).1 hy)).symm
    | succ j ih =>
      intro hj
      have hCj := ih (Nat.le_of_succ_le hj)
      let l : Fin r := ⟨j, hj⟩
      let L : Submodule (MRingOver S ι) (F (j + 1)) := (F j).comap (F (j + 1)).subtype
      have hq' := (GradedSubquot.proof S K ι M 𝓜 (G j) (G (j + 1)) hgr (hGh j) (hGh (j + 1))
        (hFmono (Nat.le_succ j))).2
      have hml : m l ∈ F (j + 1) := Submodule.subset_span ⟨l, Nat.lt_succ_self j, rfl⟩

      let ψ : MRingOver S ι →ₗ[MRingOver S ι] (F (j + 1) ⧸ L) :=
        LinearMap.toSpanSingleton _ _ (L.mkQ ⟨m l, hml⟩)
      have hψ : ∀ p, ψ p = L.mkQ (p • ⟨m l, hml⟩) := fun p => (L.mkQ.map_smul p _).symm
      have hker : ∀ p, ψ p = 0 ↔ p ∈ 𝔭 l := by
        intro p
        rw [hψ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact hcol l p
      let φ : (MRingOver S ι ⧸ 𝔭 l) →ₗ[MRingOver S ι] (F (j + 1) ⧸ L) :=
        (𝔭 l).liftQ ψ fun p hp => (LinearMap.mem_ker).2 ((hker p).2 hp)
      have hφ : ∀ p, φ (Ideal.Quotient.mk (𝔭 l) p) = ψ p := fun _ => rfl
      have hinj : Function.Injective φ := LinearMap.ker_eq_bot.1
        (Submodule.ker_liftQ_eq_bot _ _ _ fun p hp => (hker p).1 (LinearMap.mem_ker.1 hp))

      have hdec : ∀ y ∈ F (j + 1), ∃ p : MRingOver S ι, y - p • m l ∈ F j := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨l', hl', rfl⟩ := hx
          rcases Nat.lt_succ_iff_lt_or_eq.1 hl' with h | h
          · exact ⟨0, by rw [zero_smul, sub_zero]; exact Submodule.subset_span ⟨l', h, rfl⟩⟩
          · exact ⟨1, by rw [one_smul, show l' = l from Fin.ext h, sub_self]; exact (F j).zero_mem⟩
        | zero => exact ⟨0, by rw [zero_smul, sub_zero]; exact (F j).zero_mem⟩
        | add x y _ _ hx hy =>
          obtain ⟨p, hp⟩ := hx
          obtain ⟨p', hp'⟩ := hy
          refine ⟨p + p', ?_⟩
          have : x + y - (p + p') • m l = (x - p • m l) + (y - p' • m l) := by rw [add_smul]; abel
          rw [this]
          exact (F j).add_mem hp hp'
        | smul a x _ hx =>
          obtain ⟨p, hp⟩ := hx
          refine ⟨a * p, ?_⟩
          rw [mul_smul, ← smul_sub]
          exact (F j).smul_mem a hp
      have hsurj : Function.Surjective φ := by
        intro q
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective L q
        obtain ⟨p, hp⟩ := hdec y y.2
        refine ⟨Ideal.Quotient.mk (𝔭 l) p, ?_⟩
        rw [hφ, hψ, Submodule.mkQ_apply, Submodule.Quotient.eq]
        show ((p • ⟨m l, hml⟩ - y : F (j + 1)) : M) ∈ F j
        rw [Submodule.coe_sub, Submodule.coe_smul, ← neg_sub]
        exact (F j).neg_mem hp

      have hA := H1VanishingDevissage.isMGraded_shift (QuotPartGraded.proof S K ι (𝔭 l) (h𝔭 l).2.1) (-c l)
      have hG : KH.IsMGradedMap S ι (fun d => KH.quotPart S (𝔭 l) (d + -c l))
          (quotGrading (subGrading 𝓜 (F (j + 1))) L) φ := by
        intro d x hx
        refine (Submodule.span_le (p := (quotGrading (subGrading 𝓜 (F (j + 1))) L d).comap
          (φ.restrictScalars S))).2 ?_ hx
        rintro _ ⟨p, ⟨h0, hp⟩, rfl⟩
        refine ⟨p • ⟨m l, hml⟩, ?_, (hψ p).symm⟩
        have h := hgr.2 _ (c l) p (m l) hp (hm l)
        have hd : c l + (fun k => (((d + -c l) k).toNat : ℤ)) = d := by
          funext k
          have := h0 k
          simp only [Pi.add_apply, Pi.neg_apply] at this ⊢
          rw [Int.toNat_of_nonneg this]
          ring
        rw [hd] at h
        exact h
      have hCq := hiso _ _ _ _ φ hA hq' hG hinj hsurj (hq (𝔭 l) (h𝔭 l).1 (h𝔭 l).2.1 (-c l))
      let g := Submodule.inclusion (hFmono (Nat.le_succ j))
      have hex : LinearMap.range g = LinearMap.ker L.mkQ := by
        rw [Submodule.range_inclusion, Submodule.ker_mkQ]
      have hgG : KH.IsMGradedMap S ι (subGrading 𝓜 (F j)) (subGrading 𝓜 (F (j + 1))) g := fun _ _ hx => hx
      have hhG : KH.IsMGradedMap S ι (subGrading 𝓜 (F (j + 1))) (quotGrading (subGrading 𝓜 (F (j + 1))) L)
          L.mkQ := fun _ _ hx => Submodule.mem_map_of_mem hx
      exact hext _ _ _ _ _ _ g L.mkQ (hgrF j) (hgrF (j + 1)) hq' hgG hhG
        (Submodule.inclusion_injective _) (Submodule.mkQ_surjective _) hex hCj hCq
  have hFr : F r = ⊤ := by
    rw [← hspan]
    simp [F, G]
  exact hiso _ M _ 𝓜 (F r).subtype (hgrF r) hgr (fun _ _ hx => hx) (Submodule.injective_subtype _)
    (fun y => ⟨⟨y, hFr ▸ Submodule.mem_top⟩, rfl⟩) (key r le_rfl)
end GroundTheory.Heights₂.Heights.Kleiman.KHTheoremS
