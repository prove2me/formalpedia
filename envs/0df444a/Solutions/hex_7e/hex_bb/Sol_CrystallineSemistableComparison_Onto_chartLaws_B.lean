-- Prove2me | solution 1 for CrystallineSemistableComparison.Onto.chartLaws_B
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:04:21.450785+00:00
-- url     : https://prove2.me/submissions/e76ce2d3-cad1-4e88-8661-501dae7efac5

import Definitions.hex_9e.hex_97.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveBot
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_94.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBGen
import Definitions.hex_ce.hex_96.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBAlg
import Definitions.hex_33.hex_12.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_CLBKer
import Definitions.hex_73.hex_64.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_EtaleChartBaseChange_ChartLawsB
import Theorems.hex_55.hex_d3.Thm_CrystallineSemistableComparison_Onto_strV_appLE
import Theorems.hex_03.hex_a1.Thm_CrystallineSemistableComparison_Onto_strV_app
import Theorems.hex_8e.hex_39.Thm_CrystallineSemistableComparison_Onto_rs_appLE
import Theorems.hex_27.hex_28.Thm_CrystallineSemistableComparison_Onto_card_ne
import Theorems.hex_5e.hex_b4.Thm_CrystallineSemistableComparison_Onto_CLB_app_surj
import Theorems.hex_cf.hex_81.Thm_CrystallineSemistableComparison_Onto_CLB_chart_etale
import Theorems.hex_a6.hex_96.Thm_CrystallineSemistableComparison_Onto_CLB_coord_nzd
import Theorems.hex_52.hex_68.Thm_CrystallineSemistableComparison_Onto_CLB_etale_reindex
import Theorems.hex_1a.hex_fa.Thm_CrystallineSemistableComparison_Onto_CLB_ker_snd
import Theorems.hex_78.hex_78.Thm_CrystallineSemistableComparison_Onto_CLB_quot_etale
import Theorems.hex_bc.hex_f9.Thm_CrystallineSemistableComparison_P_rel
import Theorems.hex_6f.hex_12.Thm_CrystallineSemistableComparison_Pb_coord_res
import Theorems.hex_2e.hex_2b.Thm_GlobalTheory_Retract_etale
import Theorems.hex_59.hex_08.Thm_GlobalTheory_Serre_IsTensor_etale
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb CLB
variable {K : Type} [CommRing K] {W Z Y : Scheme.{0}}
namespace CrystallineSemistableComparison.Onto
theorem _root_.solution : ∀ (K : Type) [Field K] (W Z Y : Scheme.{0}) (q : Z ⟶ Spec (CommRingCat.of K)) (i : W ⟶ Z)
    [IsClosedImmersion i] (π : Y ⟶ Z) (d : ℕ) (V : Z.Opens) (c : BChart q i π d V),
    ∀ (k : Fin d) (D : Y.Opens) (h : D ≤ c.C k), IsAffineOpen D → Nonempty (Coord (π ≫ q) D (c.n + d)) ∧
      Nonempty (Coord (pullback.snd i π ≫ π ≫ q) (pullback.snd i π ⁻¹ᵁ D) (c.n + d - 1)) ∧
      RingHom.ker ((pullback.snd i π).app D).hom = Ideal.span {(π.appLE V D (h.trans (c.C_le k))).hom (c.t k)} ∧
      ∀ (a : ℕ) (ω : Om K (Sec (π ≫ q) D) a),
        (show Sec (π ≫ q) D from (π.appLE V D (h.trans (c.C_le k))).hom (c.t k)) • ω = 0 → ω = 0 := by
  intro K _ W Z Y q i _ π d V c k D h hD
  have hDV : D ≤ π ⁻¹ᵁ V := h.trans (c.C_le k)
  set φ := (π.appLE V (c.C k) (c.C_le k)).hom with hφ
  set yC : Fin c.n ⊕ Fin d → Γ(Y, c.C k) := Sum.elim (φ ∘ c.x) (fun j => if j = k then φ (c.t k) else c.u k j) with hyC
  have hC := chart_etale (strV q V) c.x c.t c.etale φ (c.u k) k (c.surj k) (c.rel k)
  let cC : Coord (π ≫ q) (c.C k) (c.n + d) :=
    ⟨c.C_aff k, yC ∘ finSumFinEquiv.symm, by
      rw [strV_appLE q π V (c.C k) (c.C_le k)]
      exact etale_reindex _ _ _ hC⟩
  obtain ⟨cD, hcD⟩ := coord_res cC h hD
  set j0 : Fin (c.n + d) := finSumFinEquiv (Sum.inr k) with hj0
  set τ := (π.appLE V D hDV).hom (c.t k) with hτ
  have ht : cD.t j0 = τ := by
    rw [hcD]
    change rs h (yC (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr k)))) = _
    rw [Equiv.symm_apply_apply]
    simp only [hyC, Sum.elim_inr, hφ]
    exact rs_appLE π V (c.C k) D (c.C_le k) h (c.t k)

  have hrel : ∀ j, φ (c.t j) = φ (c.t k) * c.u k j := by
    intro j
    have hm : MvPolynomial.C (c.t j) - MvPolynomial.C (c.t k) * MvPolynomial.X j ∈
        RingHom.ker (MvPolynomial.eval₂Hom φ (c.u k)) := by
      rw [c.rel k]
      exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
    rw [RingHom.mem_ker] at hm
    simpa [sub_eq_zero] using hm
  have hker : RingHom.ker ((pullback.snd i π).app D).hom = Ideal.span {τ} := by
    rw [ker_snd i π V c.affine D hD hDV, c.ker, Ideal.map_span]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_span_singleton']
      refine ⟨rs h (c.u k j), ?_⟩
      rw [hτ, ← rs_appLE π V (c.C k) D (c.C_le k) h, ← rs_appLE π V (c.C k) D (c.C_le k) h, ← map_mul, ← hφ,
        hrel j, mul_comm]
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.subset_span ⟨c.t k, ⟨k, rfl⟩, rfl⟩
  refine ⟨⟨cD⟩, ?_, hker, ?_⟩
  · have hsurj := app_surj (pullback.snd i π) D hD
    have hq := quot_etale (strV (π ≫ q) D) cD.t j0 cD.etale ((pullback.snd i π).app D).hom hsurj (by rw [hker, ht])
    let e : Fin (c.n + d - 1) ≃ {j : Fin (c.n + d) // j ≠ j0} :=
      (Fintype.equivFinOfCardEq (card_ne (c.n + d) j0)).symm
    refine ⟨⟨hD.preimage (pullback.snd i π), (fun j : {j : Fin (c.n + d) // j ≠ j0} =>
      ((pullback.snd i π).app D).hom (cD.t j)) ∘ e, ?_⟩⟩
    rw [strV_app (π ≫ q) (pullback.snd i π) D]
    exact etale_reindex _ _ _ hq
  · intro a ω hω
    have hal : algebraMap K (Sec (π ≫ q) D) = strV (π ≫ q) D := rfl
    have he : (MvPolynomial.eval₂Hom (algebraMap K (Sec (π ≫ q) D)) (cD.t : Fin (c.n + d) → Sec (π ≫ q) D)).Etale := by
      rw [hal]; exact cD.etale
    have key : ∀ ω' : Om K (Sec (π ≫ q) D) a, (cD.t j0 : Sec (π ≫ q) D) • ω' = 0 → ω' = 0 :=
      coord_nzd (K := K) (B := Sec (π ≫ q) D) _ he j0 a
    apply key
    rw [ht]
    exact hω
end CrystallineSemistableComparison.Onto
