-- Prove2me | solution 1 for GlobalTheory.ZJ.Core.exists_gen_normOne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T07:29:23.388127+00:00
-- url     : https://prove2.me/submissions/ff9ccd16-0326-4e0c-aa8f-6b46d9e15c74

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_3b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AbelianSchemeProperClosureDataBasicProperties
import Definitions.hex_b7.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemPadicAlgClValuationSubringIffNormLeOne
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFacOfClosedPoint
import Theorems.hex_62.hex_52.Thm_GlobalTheory_ZJ_CubeGen_ev_gs
import Theorems.hex_16.hex_58.Thm_GlobalTheory_ZJ_CubeGen_range_subset_iff
import Theorems.hex_77.hex_fb.Thm_GlobalTheory_ZJ_CubeGen_mem_nonzeroLocus_iff
import Theorems.hex_8b.hex_6d.Thm_GlobalTheory_ZJ_CubeGen_six_comp
import Theorems.hex_61.hex_97.Thm_GlobalTheory_ZJ_CubeGen_six_push
import Theorems.hex_87.hex_ce.Thm_GlobalTheory_ZJ_CubeGen_exists_gen_cube
import Theorems.hex_d4.hex_c9.Thm_GlobalTheory_ZJ_CubeGen_exists_fac_of_closedPoint
import Theorems.hex_49.hex_aa.Thm_GlobalTheory_ZJ_CubeGen_exists_fac
import Theorems.hex_f5.hex_0f.Thm_GlobalTheory_ZJ_CubeGen_mem_preInter
import Theorems.hex_94.hex_95.Thm_GlobalTheory_ZJ_CubeGen_intAt_mono
import Theorems.hex_9e.hex_82.Thm_GlobalTheory_ZJ_Core_isIntegral_G
import Theorems.hex_38.hex_ae.Thm_GlobalTheory_ZJ_Core_isOpenImmersion_a
import Theorems.hex_b4.hex_c5.Thm_GlobalTheory_ZJ_Core_isPullback_a
import Theorems.hex_88.hex_96.Thm_GlobalTheory_ZJ_Core_nonempty_A
import Theorems.hex_07.hex_a0.Thm_GlobalTheory_ZJ_core_basic
import Theorems.hex_ff.hex_31.Thm_GlobalTheory_padicAlgCl_integral_points
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ
open CubeGen
namespace GlobalTheory.ZJ
namespace Core
theorem _root_.solution : ∀ (C : Core) (L : C.Law) (T : C.Theta) (Om : Set C.G.toScheme) (ν), IsOpen Om → T.Norms Om ν → L.CompanionTheory Om → (∀ w : C.G.toScheme, IsClosed ({w} : Set C.G.toScheme) → ∃ (W : C.G.toScheme.Opens) (W₀ : C.A.left.Opens) (gen₀ : LB.Gen (T.L.L.pull W₀.ι)), w ∈ W ∧ (W₀ : Set C.A.left).Nonempty ∧ gen₀.IsGen ∧ ∀ (p : ℕ) [Fact p.Prime] (x : Sp (PadicAlgCl p) ⟶ W₀.toScheme), IntAt (W₀.ι ≫ C.a) W x → NormOne ν gen₀ x) := by
  intro C L T Om ν hOm hN h6 w hw
  letI := L.grp
  haveI := L.comm
  haveI := C.isOpenImmersion_a
  obtain ⟨N, b, c, K, _, t, x', b', c', hx', hb', hc', hsix⟩ := h6 w hw

  let X : C.G.toScheme.Opens := C.GG.hom ⁻¹ᵁ N
  let n : X.toScheme ⟶ N.toScheme := C.GG.hom ∣_ N
  have hn : n ≫ N.ι = X.ι ≫ C.GG.hom := morphismRestrict_ι _ _
  let TG : Over C.Z := Over.mk (X.ι ≫ C.GG.hom)
  let m : TG ⟶ Over.mk N.ι := Over.homMk n hn
  let xG : TG ⟶ C.GG := Over.homMk X.ι rfl
  let V : Fin 6 → (X.toScheme ⟶ C.G.toScheme) := fun i => (six xG (m ≫ b) (m ≫ c) i).left
  let W' : X.toScheme.Opens := preInter V Om hOm
  have hwW : w ∈ X.ι ''ᵁ W' := by
    let s : Sp K := IsLocalRing.closedPoint K
    have hs : x'.left s = w := by
      have : x'.left s ∈ Set.range x'.left := ⟨s, rfl⟩
      rwa [hx'] at this
    have hw' : x'.left ≫ C.GG.hom = t ≫ N.ι := Over.w x'
    obtain ⟨r, hr⟩ := exists_fac_of_closedPoint x'.left X (by
      change (x'.left ≫ C.GG.hom) s ∈ N
      rw [hw']
      exact (t s).2)
    have hrn : r ≫ n = t := by
      rw [← cancel_mono N.ι, Category.assoc, hn, ← Category.assoc, hr, hw']
    refine ⟨r s, mem_preInter.2 fun i => ?_, (congrArg (fun q => q s) hr).trans hs⟩
    have e := six_comp (T := TG) (T' := Over.mk (t ≫ N.ι)) r xG (m ≫ b) (m ≫ c) x' b' c' hr.symm
      (hb'.trans (by rw [← hrn]; exact Category.assoc _ _ _)) (hc'.trans (by rw [← hrn]; exact Category.assoc _ _ _)) i
    have : (six x' b' c' i).left s ∈ Om := hsix _ (by fin_cases i <;> simp [six]) ⟨s, rfl⟩
    rw [e] at this
    exact this

  let XA : C.A.left.Opens := C.a ⁻¹ᵁ X
  let ρ : XA.toScheme ⟶ X.toScheme := C.a ∣_ X
  have hρ : ρ ≫ X.ι = XA.ι ≫ C.a := morphismRestrict_ι _ _
  let TA : Over C.U.toScheme := Over.mk (XA.ι ≫ C.A.hom)
  let xA : TA ⟶ C.A := Over.homMk XA.ι rfl
  have lft : ∀ d : TG ⟶ C.GG, ∃ d' : TA ⟶ C.A, d'.left ≫ C.a = ρ ≫ d.left := fun d => by
    have sq : (ρ ≫ d.left) ≫ C.GG.hom = (XA.ι ≫ C.A.hom) ≫ C.U.ι := by
      rw [Category.assoc, Over.w d, Category.assoc, ← C.isPullback_a.w]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ C.GG.hom) hρ).trans (Category.assoc _ _ _))
    exact ⟨Over.homMk (C.isPullback_a.lift _ _ sq) (C.isPullback_a.lift_snd _ _ _), C.isPullback_a.lift_fst _ _ _⟩
  obtain ⟨bA, hbA⟩ := lft (m ≫ b)
  obtain ⟨cA, hcA⟩ := lft (m ≫ c)
  let VA : Fin 6 → (XA.toScheme ⟶ C.A.left) := fun i => (six xA bA cA i).left
  have hVA : ∀ i, VA i ≫ C.a = ρ ≫ V i := fun i =>
    six_push L.pull (T := TG) (T' := TA) ρ xG (m ≫ b) (m ≫ c) xA bA cA hρ.symm hbA hcA i
  have hVs : ∀ i, VA i ≫ C.A.hom = XA.ι ≫ C.A.hom := fun i => Over.w (six xA bA cA i)

  have key : ∀ (p : ℕ) [Fact p.Prime] (q : Sp (PadicAlgCl p) ⟶ XA.toScheme), IntAt (XA.ι ≫ C.a) (X.ι ''ᵁ W') q →
      (∀ i, IntAt C.a Om (q ≫ VA i)) ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ i j, Set.range (q ≫ VA i) ⊆ T.L.L.U j →
        ‖valF (q ≫ VA i) _ (T.θ.f j)‖ * ν p (q ≫ VA i) j = δ := by
    intro p _ q ⟨β, hβ, y, hy, hyβ⟩
    obtain ⟨β', rfl⟩ := exists_fac_of_closedPoint β X (hyβ ▸ y.2)
    have e₁ : gPt p ≫ β' = q ≫ ρ := by
      rw [← cancel_mono X.ι, Category.assoc, hβ, Category.assoc, hρ]
    have e₂ : β' (cPt p) = y := X.ι.injective hyβ.symm
    have I : ∀ i, IntAt C.a Om (q ≫ VA i) := fun i => ⟨β' ≫ V i, by
      rw [← Category.assoc, e₁, Category.assoc, Category.assoc, hVA], by
      have := mem_preInter.1 hy i
      rwa [← e₂] at this⟩
    obtain ⟨δ, hδ, H⟩ := hN.theta p (q ≫ XA.ι ≫ C.A.hom)
    exact ⟨I, δ, hδ, fun i j hj => (H _ j (by rw [Category.assoc, hVs]) hj (intAt_mono (I i))).2.2 (I i)⟩
  let W₁ : XA.toScheme.Opens := preInter VA (Out.nonzeroLocus T.θ) (Out.nonzeroLocus T.θ).isOpen
  let W₀ : C.A.left.Opens := XA.ι ''ᵁ W₁
  have hne : (W₀ : Set C.A.left).Nonempty := by
    haveI := C.isIntegral_G
    obtain ⟨-, h₂, -, -, h₅, -⟩ := core_basic C
    haveI := C.lft
    obtain ⟨a₀⟩ := C.nonempty_A
    obtain ⟨p, _, β, hβ, hU⟩ := padicAlgCl_integral_points.1 C.G.toScheme (C.GG.hom ≫ C.π) w hw
      C.a.opensRange ⟨_, a₀, rfl⟩
    obtain ⟨q', hq'⟩ := exists_fac (gPt p ≫ β) C.a hU
    have hwX : w ∈ X := by
      obtain ⟨y, -, rfl⟩ := hwW
      exact y.2
    obtain ⟨β', hβ'⟩ := exists_fac_of_closedPoint β X (hβ ▸ hwX)
    let z : Sp (PadicAlgCl p) := IsLocalRing.closedPoint (PadicAlgCl p)
    obtain ⟨q, rfl⟩ := exists_fac_of_closedPoint q' XA (by
      change (q' ≫ C.a) z ∈ X
      rw [hq', ← hβ']
      exact (β' (gPt p z)).2)
    obtain ⟨-, δ, hδ, H⟩ := key p q ⟨β, by rw [← hq', Category.assoc], hβ ▸ hwW⟩
    refine ⟨_, q z, mem_preInter.2 fun i => ?_, rfl⟩
    obtain ⟨j, hj⟩ := exists_chart T.L.isLB ((q ≫ VA i) z)
    have e := H i j ((range_subset_iff _ z _).2 hj)
    refine (mem_nonzeroLocus_iff T.θ (q ≫ VA i) z hj).2 ?_
    have h0 : ev z (gs (q ≫ VA i) z _ (T.θ.f j)) ≠ 0 := fun h0 => by
      rw [← ev_gs _ z hj, h0, norm_zero, zero_mul] at e
      exact hδ.ne e
    simpa using (IsUnit.mk0 _ h0).map (ev z).symm
  obtain ⟨k, hk⟩ := exists_fac W₀.ι XA.ι (by
    rintro _ ⟨y, rfl⟩
    obtain ⟨y', -, e⟩ := y.2
    exact ⟨y', e⟩)
  have hk₁ : ∀ y, k y ∈ W₁ := fun y => by
    obtain ⟨y', h, e⟩ := y.2
    have : k y = y' := XA.ι.injective ((congrArg (fun q => q y) hk).trans e.symm)
    exact this ▸ h
  let T₀ : Over C.U.toScheme := Over.mk (W₀.ι ≫ C.A.hom)
  let κ : T₀ ⟶ TA := Over.homMk k ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ C.A.hom) hk))
  let x₀ : T₀ ⟶ C.A := Over.homMk W₀.ι rfl
  have h₀ : ∀ i, (six x₀ (κ ≫ bA) (κ ≫ cA) i).left = k ≫ VA i := fun i =>
    six_comp (T := TA) (T' := T₀) k xA bA cA _ _ _ hk.symm rfl rfl i
  obtain ⟨g, hg, H⟩ := exists_gen_cube T.L T.cub T.θ x₀ (κ ≫ bA) (κ ≫ cA) fun i y => by
    rw [h₀]
    exact mem_preInter.1 (hk₁ y) i
  refine ⟨X.ι ''ᵁ W', W₀, g, hwW, hne, hg, fun p _ q hq => ?_⟩
  obtain ⟨β, hβ, hβW⟩ := hq
  obtain ⟨I, δ, hδ, Hδ⟩ := key p (q ≫ k) ⟨β, by rw [hβ, ← hk]; simp only [Category.assoc], hβW⟩
  refine H ν hN.isNrm p q δ hδ (hN.rig p _ ⟨β ≫ C.GG.hom, ?_, trivial⟩) (hN.cube p _ fun i => ?_) fun i j hj => ?_
  · rw [← Category.assoc, hβ]
    simp only [Category.assoc]
    rw [C.isPullback_a.w]
    exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _)
  · have e : ∀ i, (q ≫ (lift x₀ (lift (κ ≫ bA) (κ ≫ cA))).left) ≫ (x3 C.A i).left =
        q ≫ (![x₀, κ ≫ bA, κ ≫ cA] i).left := fun i => by
      rw [Category.assoc, ← Over.comp_left]
      fin_cases i <;> simp [x3]
    rw [e]
    fin_cases i
    · exact ⟨β, hβ.trans (Category.assoc _ _ _).symm, trivial⟩
    · have := intAt_mono (I 4)
      rw [Category.assoc] at this
      exact this
    · have := intAt_mono (I 5)
      rw [Category.assoc] at this
      exact this
  · rw [h₀] at hj ⊢
    rw [← Category.assoc] at hj ⊢
    exact Hδ i j hj
end Core
end GlobalTheory.ZJ
