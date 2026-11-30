-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.exists_regular_section_generator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:38:53.945369+00:00
-- url     : https://prove2.me/submissions/e6e01162-b01a-4d6d-8ba8-54f267286ce0

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ff.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemRegAtOfCodimOne
import Definitions.hex_6a.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrOrderExistsUnitEqUnitMulZpowIff
import Definitions.hex_aa.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveOfDualHomomorphismKernelKilled
import Definitions.hex_f1.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsMaxRatioCleared
import Definitions.hex_be.hex_08.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormalNoethLocalDimOneIsDVR
import Definitions.hex_13.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsRegularSectionGenerator
import Theorems.hex_37.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_unitAt_gp
import Theorems.hex_b9.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_zpow_mem_regAt
import Theorems.hex_ec.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_exists_orders
import Theorems.hex_3c.hex_eb.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_finite_and_exists
import Theorems.hex_1d.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_gen_div_mem
import Theorems.hex_56.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_exists_local_gen
import Theorems.hex_93.hex_40.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_change_gen
import Theorems.hex_c6.hex_7c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ConstReg_regular_const
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_28.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_mem_of_pow_mem
import Theorems.hex_30.hex_be.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_max_ratio_cleared
import Theorems.hex_18.hex_70.Thm_GlobalTheory_CompanionTheory_Ar_Flat_mem_regAt_of_codim_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ZLat
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
open GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat
namespace GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat
namespace _root_.GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O Ω] (s : X ⟶ Spec (CommRingCat.of O)) [IsProper s] (ϖ : O), Irreducible ϖ → Function.Injective (algebraMap O Ω) → ξ ≫ s = Spec.map (CommRingCat.ofHom (algebraMap O Ω)) → IsCptGen ξ → NormalCpt ξ → (zeroSet ξ (algebraMap O Ω ϖ)).Nonempty → ∀ (L : Lat ξ Ω) (σ : Ω), L.IsVB 1 ⊤ → (∀ p ∈ genFibre O ξ, L.IsGenAt p σ) → ∃ (M : ℕ) (a : ℤ), 0 < M ∧ (∀ (p : Cpt ξ) (e : Ω), L.IsGenAt p e → algebraMap O Ω ϖ ^ a / (σ / e) ^ M ∈ regAt ξ p) ∧ ∃ p : Cpt ξ, ¬ unitAt ξ p (algebraMap O Ω ϖ) ∧ ringKrullDim (X.presheaf.stalk p.1) = 1 ∧ OrderAt L σ (algebraMap O Ω ϖ) M a p := by
  intro X Ω _ ξ O _ _ _ _ s _ ϖ hϖ hinj hs hg hn hz L σ hvb hgen
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian s
  haveI : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace s
  have hne : ∀ o : O, o ≠ 0 → algebraMap O Ω o ≠ 0 := fun o ho e =>
    ho (hinj (by rw [e, map_zero]))
  have ht0 : algebraMap O Ω ϖ ≠ 0 := hne ϖ hϖ.ne_zero
  have hreg : ∀ (p : Cpt ξ) (o : O), algebraMap O Ω o ∈ regAt ξ p := fun p o =>
    (GlobalTheory.CompanionTheory.Ar.Flat.ConstReg.regular_const X Ω ξ O s hs p o).1
  have hunit : ∀ (p : Cpt ξ) (o : O), unitAt ξ p (algebraMap O Ω o) ↔ o ∉ (s p.1).asIdeal :=
    fun p o => (GlobalTheory.CompanionTheory.Ar.Flat.ConstReg.regular_const X Ω ξ O s hs p o).2 hg
  have hσ : σ ≠ 0 := (hgen (gp ξ) fun o ho => unitAt_gp hg (hne o ho)).1
  have hog : ϖ ∉ (s (genPt ξ)).asIdeal := (hunit (gp ξ) ϖ).1 (unitAt_gp hg ht0)
  obtain ⟨hfin, hex⟩ := finite_and_exists hg s ϖ hog

  have hgf : ∀ q : Cpt ξ, unitAt ξ q (algebraMap O Ω ϖ) → q ∈ genFibre O ξ := by
    intro q hq o ho
    rw [hunit]
    intro hmem
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ho hϖ
    have hP : (s q.1).asIdeal.IsPrime := (s q.1).isPrime
    rw [hu] at hmem
    rcases hP.mem_or_mem hmem with h1 | h1
    · exact hP.ne_top ((Ideal.eq_top_iff_one _).2 (by
        have := Ideal.mul_mem_left _ ((u⁻¹ : Oˣ) : O) h1
        rwa [Units.inv_mul] at this))
    · exact (hunit q ϖ).1 hq (hP.mem_of_pow_mem n h1)
  let S : Type := {p : Cpt ξ // ϖ ∈ (s p.1).asIdeal ∧ ringKrullDim (X.presheaf.stalk p.1) = 1}
  haveI : Fintype S := hfin.fintype
  haveI : Nonempty S := by
    obtain ⟨q, hq, hnu⟩ := hz
    have hq' : ϖ ∈ (s (⟨q, hq⟩ : Cpt ξ).1).asIdeal := by
      by_contra hc
      exact hnu ((hunit ⟨q, hq⟩ ϖ).2 hc)
    obtain ⟨p, hp⟩ := hex ⟨q, hq⟩ hq'
    exact ⟨⟨p, hp⟩⟩
  have hgenAt : ∀ p : Cpt ξ, ∃ e : Ω, L.IsGenAt p e := fun p => by
    obtain ⟨U, e, hp, he⟩ := exists_local_gen hvb p
    exact ⟨e, he p hp⟩
  choose e he using hgenAt
  have hord : ∀ i : S, ∃ (m : ℕ) (n : ℤ), 0 < m ∧ ∀ (M : ℕ) (a : ℤ),
      ((M : ℤ) * n ≤ a * m → algebraMap O Ω ϖ ^ a / (σ / e i.1) ^ M ∈ regAt ξ i.1) ∧
      ((M : ℤ) * n = a * m → unitAt ξ i.1 ((σ / e i.1) ^ M / algebraMap O Ω ϖ ^ a)) := fun i =>
    exists_orders hg hn i.1 i.2.2 (hreg _ ϖ) ht0 (fun hu => (hunit _ ϖ).1 hu i.2.1)
      (div_ne_zero hσ (he i.1).1)
  choose m n hm H using hord
  obtain ⟨M, a, i₀, hM, hle, heq⟩ := exists_max_ratio_cleared S n m hm

  have hone : ∀ q : Cpt ξ, ringKrullDim (X.presheaf.stalk q.1) = 1 → ∀ e' : Ω, L.IsGenAt q e' →
      algebraMap O Ω ϖ ^ a / (σ / e') ^ M ∈ regAt ξ q := by
    intro q hq e' he'
    by_cases hu : unitAt ξ q (algebraMap O Ω ϖ)
    · have hσq := hgen q (hgf q hu)
      have e1 : algebraMap O Ω ϖ ^ a / (σ / e') ^ M = algebraMap O Ω ϖ ^ a * (e' / σ) ^ M := by
        rw [div_eq_mul_inv, ← inv_pow, inv_div]
      rw [e1]
      exact mul_mem (zpow_mem_regAt hu a) (pow_mem (gen_div_mem hσq he') M)
    · have hmem : ϖ ∈ (s q.1).asIdeal := by
        by_contra hc
        exact hu ((hunit q ϖ).2 hc)
      let i : S := ⟨q, hmem, hq⟩
      have h1 := (H i M a).1 (hle i)
      have h2 : algebraMap O Ω ϖ ^ a / (σ / e') ^ M =
          algebraMap O Ω ϖ ^ a / (σ / e q) ^ M * (e' / e q) ^ M :=
        change_gen hσ (he q).1 he'.1
      rw [h2]
      exact mul_mem h1 (pow_mem (gen_div_mem (he q) he') M)
  refine ⟨M, a, hM, fun p e' he' => ?_, i₀.1, fun hu => (hunit _ ϖ).1 hu i₀.2.1, i₀.2.2, ?_⟩
  · obtain ⟨U, b, hpU, hb⟩ := exists_local_gen hvb p
    have h0 : algebraMap O Ω ϖ ^ a / (σ / b) ^ M ∈ regAt ξ p :=
      GlobalTheory.CompanionTheory.Ar.Flat.mem_regAt_of_codim_one X Ω ξ hg hn p _ fun q hqp hq =>
        hone q hq b (hb q (hqp.mem_open U.isOpen hpU))
    rw [change_gen (e := b) hσ (hb p hpU).1 he'.1]
    exact mul_mem h0 (pow_mem (gen_div_mem (hb p hpU) he') M)
  · unfold OrderAt
    refine ⟨e i₀.1, σ / e i₀.1, (he i₀.1).1, (he i₀.1).2, ?_, (H i₀ M a).2 heq⟩
    show σ = σ / e i₀.1 * e i₀.1
    rw [div_mul_cancel₀ _ (he i₀.1).1]
end _root_.GlobalTheory.CompanionTheory.Ar.Flat
end GlobalTheory.CompanionTheory.Ar.Flat.ZLat.GlobalTheory.CompanionTheory.Ar.Flat.ZLat
