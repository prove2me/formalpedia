-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.one_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:23:59.469668+00:00
-- url     : https://prove2.me/submissions/ed2e75a4-9ccf-496e-8319-83b599501fbe

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ChartBijOf
open CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution (hL : OneLow) (hR : OneRes) {R : Type} [CommRing R] {ι : Type} [DecidableEq ι] (A : Sy.{1} R ι) (a : ℕ)
    (hD : A.Desc) (hO : A.One a) (P : PM.{0} R ι) (hP : P.Ex)
    (E : ∀ S : Finset ι, S.Nonempty → (P.M S ≃ₗ[R] (A.K S).H a))
    (hE : ∀ (S T : Finset ι) (h : S ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty) (y : P.M S),
      E T hT (P.res h y) = (A.res h).mapH a (E S hS y))
    (X : Cx.{1} R) (f : Cx.Hom X (A.K ∅) (RingHom.id R)) (hX : ∀ j, j ≠ a → Subsingleton (X.H j))
    (r : P.M ∅ ≃ₗ[R] X.H a)
    (hr : ∀ (S : Finset ι) (hS : S.Nonempty) (y : P.M ∅),
      (A.res (Finset.empty_subset S)).mapH a (f.mapH a (r y)) = E S hS (P.res (Finset.empty_subset S) y)) (n : ℕ) :
    Function.Bijective (f.mapH n) := by
  have ne : ∀ {m : ℕ} (i : Fin (m + 1) → ι), (ent i).Nonempty := fun i => ⟨i 0, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  let φ : ∀ m, P.cech.X m → (A.coh a).cech.X m := fun m x i => E (ent i) (ne i) (x i)
  let ψ : ∀ m, (A.coh a).cech.X m → P.cech.X m := fun m y i => (E (ent i) (ne i)).symm (y i)
  have hφψ : ∀ m y, φ m (ψ m y) = y := fun m y => funext fun i => LinearEquiv.apply_symm_apply _ _
  have hφ0 : ∀ m x, φ m x = 0 → x = 0 := fun m x hx => funext fun i =>
    (LinearEquiv.map_eq_zero_iff (E (ent i) (ne i))).1 (congrFun hx i)
  have hδ : ∀ m (k : Fin (m + 2)) x, (A.coh a).cech.δ m k (φ m x) = φ (m + 1) (P.cech.δ m k x) := fun m k x => funext fun i =>
    (hE _ _ (ent_comp i k.succAbove) (ne _) (ne _) (x (i ∘ k.succAbove))).symm
  have hd : ∀ m x, (A.coh a).cech.d m (φ m x) = φ (m + 1) (P.cech.d m x) := by
    intro m x
    rw [Cos.d_apply, Cos.d_apply]
    funext i
    simp only [hδ, Finset.sum_apply, Pi.smul_apply, φ, map_sum, map_zsmul]
  have hφ1 : ∀ m x y, φ m (x - y) = φ m x - φ m y := fun m x y => funext fun i => map_sub _ _ _
  obtain ⟨-, hinj, hex, hup⟩ := hP
  have hres : (A.coh a).cech.cx.ResUpTo 1 (LinearMap.ker ((A.coh a).cech.d 0)).subtype := by
    refine ⟨fun x => x.2, fun x hx => ?_, fun y hy => ⟨⟨y, hy⟩, (one_smul R y).symm⟩, fun m y hy => ?_⟩
    · rw [one_smul]; exact Subtype.ext hx
    · have h0 : P.cech.d (m + 1) (ψ (m + 1) y) = 0 := hφ0 _ _ (by
        rw [← hd, hφψ]; exact hy)
      obtain ⟨x, hx⟩ := hup m (ψ (m + 1) y) h0
      refine ⟨φ m x, ?_⟩
      change (A.coh a).cech.d m (φ m x) = _
      rw [hd]
      change φ (m + 1) (P.cech.d m x) = _
      rw [show P.cech.d m x = ψ (m + 1) y from hx.trans (one_smul R _), hφψ, one_smul]
  obtain ⟨hz, -⟩ := hR R ι A a hD hO hres
  obtain ⟨-, hin', hex'⟩ := hL R ι A a hD hO
  by_cases hn : n = a
  · subst hn
    have hg : ∀ y, (A.coh n).aug (f.mapH n (r y)) = φ 0 (P.aug y) := fun y => funext fun i => hr _ (ne i) y
    constructor
    · intro x x' hxx
      obtain ⟨y, rfl⟩ := r.surjective x
      obtain ⟨y', rfl⟩ := r.surjective x'
      have h1 : φ 0 (P.aug (y - y')) = 0 := by
        rw [map_sub, hφ1, ← hg, ← hg, hxx, sub_self]
      have h2 := hinj _ (hφ0 _ _ h1)
      rw [one_smul, sub_eq_zero] at h2
      rw [h2]
    · intro z
      have h0 : P.cech.d 0 (ψ 0 ((A.coh n).aug z)) = 0 := hφ0 _ _ (by
        rw [← hd, hφψ]
        exact (hex' _).2 ⟨z, rfl⟩)
      obtain ⟨y, hy⟩ := hex _ h0
      refine ⟨r y, hin' ?_⟩
      rw [hg, show P.aug y = ψ 0 ((A.coh n).aug z) from hy.trans (one_smul R _), hφψ]
  · haveI := hX n hn
    haveI := hz n hn
    exact ⟨fun x y _ => Subsingleton.elim x y, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
end GlobalTheory.CompanionTheory.ChartBijOf
