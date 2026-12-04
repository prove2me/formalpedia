-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ChartBijOf.chartBij_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:32:09.171145+00:00
-- url     : https://prove2.me/submissions/a8b37001-32db-446e-85b7-023a70747de7

import Mathlib
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_56.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraMapConeRing
import Definitions.hex_d4.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InterEqBasicOpen
import Definitions.hex_dd.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ChartIsLocalizationAway
import Theorems.hex_7e.hex_e1.Thm_GlobalTheory_CompanionTheory_ChartBijOf_cov_bij
import Theorems.hex_7b.hex_24.Thm_GlobalTheory_CompanionTheory_ChartBijOf_chart_exists
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_09.hex_46.Thm_GlobalTheory_CompanionTheory_ChartAlg_chart_exists
import Theorems.hex_c9.hex_78.Thm_GlobalTheory_CompanionTheory_ChartBijOf_chart_ideal
import Theorems.hex_6c.hex_8b.Thm_GlobalTheory_CompanionTheory_ChartBijOf_incl_pull
import Theorems.hex_cd.hex_49.Thm_GlobalTheory_CompanionTheory_ChartBijOf_incl_res
import Theorems.hex_c4.hex_c6.Thm_GlobalTheory_CompanionTheory_ChartBijOf_inf_affine
import Theorems.hex_71.hex_3f.Thm_GlobalTheory_CompanionTheory_ChartBijOf_inf_le_C
import Theorems.hex_9c.hex_f4.Thm_GlobalTheory_CompanionTheory_ChartBijOf_loc_iso
import Theorems.hex_46.hex_f0.Thm_GlobalTheory_CompanionTheory_ChartBijOf_rel_pm
import Theorems.hex_1e.hex_81.Thm_GlobalTheory_CompanionTheory_SurjectionOntoH4_omMap_comp
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
set_option maxHeartbeats 4000000
namespace GlobalTheory.CompanionTheory.ChartBijOf
theorem _root_.solution : ChartFormsCechExact → SiteLaws → OneLow → OneRes → CovDesc → ZarRel → AffOm → OmNat → OmRes → AffRel → FormLaws →
    ChartLaws → ChartBij := by
  intro hH hS hL hR hC hZ hA hN hOR hAR hF hCL K _ _ W Z Y q i _ π d hd V hc hQ hQ' a h h' n
  obtain ⟨c⟩ := hc
  obtain ⟨C, b, hb1, hb2, ht⟩ := chart_exists K W Z Y q i π d V c
  obtain ⟨hI, hI0⟩ := chart_ideal hCL K W Z Y q i π d V c C b hb2 ht
  obtain ⟨P, eP, hPc, hPEx⟩ := rel_pm hH K (Sec q V) c.n d hd C a
  have hlaws := hCL K W Z Y q i π d V c
  have hloc : ∀ (S : Finset (Fin d)) (hS : S.Nonempty), ∃ e : Om K (Sec (π ≫ q) (S.inf c.C)) a →ₗ[K] HV (π ≫ q) (S.inf c.C) a a,
      IsOm (π ≫ q) (S.inf c.C) a e ∧
      (∀ j, j ≠ a → Subsingleton ((RC (G (π ≫ q) a) (inU (π ≫ q) (S.inf c.C)) hQ').H j)) ∧
      Function.Injective ((incl (G (π ≫ q) a) (inU (π ≫ q) (S.inf c.C)) hQ').mapH a) ∧
      ∃ E : P.M S ≃ₗ[K] (RC (G (π ≫ q) a) (inU (π ≫ q) (S.inf c.C)) hQ').H a,
        ∀ y, (incl (G (π ≫ q) a) (inU (π ≫ q) (S.inf c.C)) hQ').mapH a (E y) =
          e (omMap (b S hS : C.R S →ₐ[K] Sec (π ≫ q) (S.inf c.C)) a (eP S y : Om K (C.R S) a)) := fun S hS => by
    obtain ⟨k, hk⟩ := id hS
    obtain ⟨h1, h2, -, -⟩ := hlaws.2.2.2 k (S.inf c.C) (inf_le_C c hk) (inf_affine c hS)
    exact loc_iso hA hAR K (pullback i π) Y (π ≫ q) (pullback.snd i π) hQ' (S.inf c.C) _ _ h1 h2 a (C.I S) (b S hS) (hI S hS) (eP S)
  choose e he hone hinj E hEe using hloc
  obtain ⟨e0, he0, hone0, hinj0, r, hr0⟩ :=
    loc_iso hA hAR K W Z q i hQ V _ _ hlaws.2.1 hlaws.2.2.1 a (C.I ∅) C.base hI0 (eP ∅)
  obtain ⟨hcos, -, htop, hinf, -⟩ := hS K (pullback i π) Y Y (π ≫ q) (pullback.snd i π) (𝟙 Y)
  have hmono : ∀ D D₀ : Y.Opens, D ≤ D₀ → inU (π ≫ q) D ≤ inU (π ≫ q) D₀ := fun D D₀ hle T hT =>
    ((hinf D D₀ T).1 (by rwa [inf_eq_left.2 hle])).2
  have hall : ∀ (T : Thick (smFun Y (π ≫ q))) (S : Finset (Fin d)), (∀ α ∈ S, inU (π ≫ q) (c.C α) T) → inU (π ≫ q) (S.inf c.C) T := by
    intro T S
    induction S using Finset.induction_on with
    | empty => intro _; simpa using htop T
    | insert j S hj ih =>
      intro hT
      rw [Finset.inf_insert]
      exact (hinf _ _ T).2 ⟨hT j (Finset.mem_insert_self j S), ih fun α hα => hT α (Finset.mem_insert_of_mem hα)⟩
  have hcap : ∀ S : Finset (Fin d), S.Nonempty → capU (fun k => inU (π ≫ q) (c.C k)) S = inU (π ≫ q) (S.inf c.C) := by
    intro S hS
    funext T
    refine propext ⟨fun hT => hall T S hT.2, fun hT => ?_⟩
    obtain ⟨k, hk⟩ := hS
    exact ⟨⟨k, hmono _ _ (inf_le_C c hk) T hT⟩, fun α hα => hmono _ _ (inf_le_C c hα) T hT⟩
  have hV : capU (fun k => inU (π ≫ q) (c.C k)) ∅ ≤ inU (π ≫ q) (π ⁻¹ᵁ V) := fun T hT => by
    obtain ⟨k, hk⟩ := hT.1
    exact hmono _ _ (c.C_le k) T hk
  have hgen : ∀ (U₀ : ObjectProperty (Thick (smFun Y (π ≫ q)))) (e₀ : U₀ = fun T => ∃ α, inU (π ≫ q) (c.C α) T)
      (hle : U₀ ≤ inU (π ≫ q) (π ⁻¹ᵁ V)) (n : ℕ), Function.Bijective ((RC.res (G (π ≫ q) a) hQ' hle).mapH n) := by
    intro U₀ e₀ hle n
    subst e₀
    exact hZ K (pullback i π) Y (π ≫ q) (pullback.snd i π) hQ' (Fin d) (π ⁻¹ᵁ V) c.C
      (le_antisymm (iSup_le c.C_le) c.C_cover) hle a n
  have hZ' := hgen _ (by
    funext T
    exact propext ⟨fun hT => hT.1, fun hT => ⟨hT, fun α hα => absurd hα (Finset.notMem_empty α)⟩⟩) hV
  have hWV : ∀ S : Finset (Fin d), S.Nonempty → inU (π ≫ q) (S.inf c.C) ≤ inU (π ≫ q) (π ⁻¹ᵁ V) :=
    fun S hS => hmono _ _ (inf_le_pre c hS)
  have hWle : ∀ S T : Finset (Fin d), S ⊆ T → S.Nonempty → T.Nonempty → inU (π ≫ q) (T.inf c.C) ≤ inU (π ≫ q) (S.inf c.C) :=
    fun S T h _ _ => hmono _ _ (Finset.inf_mono h)
  refine cov_bij (G (π ≫ q) a) hQ' hL hR (fun k => inU (π ≫ q) (c.C k))
    (hC K (Fin d) _ (G (π ≫ q) a) _ _ hQ' fun k => hcos _) a P hPEx (fun S => inU (π ≫ q) (S.inf c.C)) hcap
    (inU (π ≫ q) (π ⁻¹ᵁ V)) hV hZ' hWV hWle hone E ?_ _ (pullRC π rfl a (U := inU q V) (U' := inU (π ≫ q) (π ⁻¹ᵁ V)) hQ hQ' h h')
    hone0 r ?_ n
  · intro S T hST hS' hT y
    apply hinj T hT
    rw [hEe T hT, incl_res, hEe S hS']
    obtain ⟨φ, hφ, -, hnat⟩ := hOR K Y (π ≫ q) (S.inf c.C) (T.inf c.C) (Finset.inf_mono hST) (hWle S T hST hS' hT)
    have hcomp : φ.comp (b S hS' : C.R S →ₐ[K] Sec (π ≫ q) (S.inf c.C)) =
        (b T hT : C.R T →ₐ[K] Sec (π ≫ q) (T.inf c.C)).comp (C.res hST) := AlgHom.ext fun y => by
      change φ (b S hS' y) = b T hT (C.res hST y)
      rw [hφ, hb1 S T hST hS' hT y]
    rw [hnat a _ _ (he S hS') (he T hT), hPc S T hST y, GlobalTheory.CompanionTheory.SurjectionOntoH4.omMap_comp, GlobalTheory.CompanionTheory.SurjectionOntoH4.omMap_comp, hcomp]
  · intro S hS' y
    apply hinj S hS'
    have h₁ : ∀ T, inU (π ≫ q) (S.inf c.C) T → inU q V ((smS π rfl).G.obj T) := fun T hT => h T (hWV S hS' T hT)
    obtain ⟨φ, hφ, hnat⟩ := hN K Z Y q (π ≫ q) π rfl V (S.inf c.C) (inf_le_pre c hS') h₁
    refine ((incl_pull (i := i) (π := π) a hQ hQ' V (π ⁻¹ᵁ V) (S.inf c.C) (hWV S hS') h h₁ h' (r y)).trans
      ((congrArg _ (hr0 y)).trans (hnat a _ _ he0 (he S hS') _))).trans (Eq.trans ?_ (hEe S hS' _).symm)
    refine congrArg _ ?_
    have hcomp : φ.comp (C.base : C.R ∅ →ₐ[K] Sec q V) =
        (b S hS' : C.R S →ₐ[K] Sec (π ≫ q) (S.inf c.C)).comp (C.res (Finset.empty_subset S)) := AlgHom.ext fun y => by
      change φ (C.base y) = b S hS' (C.res _ y)
      have h2 := hb2 S hS' (C.base y)
      rw [AlgEquiv.symm_apply_apply] at h2
      rw [hφ, h2]
    rw [hPc ∅ S _ y, GlobalTheory.CompanionTheory.SurjectionOntoH4.omMap_comp, GlobalTheory.CompanionTheory.SurjectionOntoH4.omMap_comp, hcomp]
end GlobalTheory.CompanionTheory.ChartBijOf
