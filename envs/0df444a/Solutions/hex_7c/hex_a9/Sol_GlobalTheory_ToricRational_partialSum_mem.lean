-- Prove2me | solution 1 for GlobalTheory.ToricRational.partialSum_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:46:40.133421+00:00
-- url     : https://prove2.me/submissions/62b3f43d-b3a3-4920-851d-254d7057a089

import Mathlib
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt
import Definitions.hex_02.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactorsStatement
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLNeZeroNat
import Definitions.hex_1e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCMValueHeckeCharacterAuxiliarySetOfEmpty
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_f8.hex_db.Thm_GlobalTheory_CMVal_OrderUnits_finPart_eq_one
import Theorems.hex_44.hex_df.Thm_GlobalTheory_ToricRational_condQ_ne_bot
import Theorems.hex_c1.hex_d1.Thm_GlobalTheory_ToricRational_exists_fixed
import Theorems.hex_eb.hex_d9.Thm_GlobalTheory_ToricRational_exists_inertia
import Theorems.hex_54.hex_1d.Thm_GlobalTheory_ToricRational_finPart_mem
import Theorems.hex_bc.hex_d8.Thm_GlobalTheory_ToricRational_isUnitOver_up
import Theorems.hex_88.hex_d6.Thm_GlobalTheory_ToricRational_modF_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom GlobalTheory.ToricDistribution
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (lamF upIdele)
open GlobalTheory GlobalTheory.ToricRational
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field
variable {R : Ranks} {H : Host R} {I : Type} [Fintype I] {φ : I → H.E →+* ℂ} {s : ℕ} {κ : I → ℕ} {𝔣 : Ideal (OF H.E)} {χ : HChar H.E}
theorem solution (hA : GlobalTheory.Published.GlobalArtinReciprocity) (hG : RatioConj) (hU : UnramFin H.E) (hD : IsHostDatum H φ s κ 𝔣 χ)
    {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (hk : IsAlgClosed (IsLocalRing.ResidueField O)) {l : ℕ} (hl : l ≠ 0) (hO : (l : O) ∈ IsLocalRing.maximalIdeal O)
    (ι : ℂ →+* AlgebraicClosure (FractionRing O))
    (hE : ∀ (σ : H.E →+* ℂ) (x : H.E), ι (σ x) ∈ (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).range)
    (S : Finset (HeightOneSpectrum (𝓞 H.E)))
    (hS : ∀ P ∉ S, ι (χ.val P : ℂ) ∈ (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).range)
    {T₀ : ℂ} (hT₀ : IsToricSum φ s κ (condQ 𝔣 ∅) χ T₀) (h0 : T₀ ≠ 0)
    {Q : Finset (HeightOneSpectrum (OF H.E))} (hQ : IsFinSetSplitPlacesCoprimeConductor 𝔣 Q) [Finite (PicO (condQ 𝔣 Q))]
    {T : PicO (condQ 𝔣 Q) → ℂ} (hT : ∀ q, IsClassTerm φ s κ (condQ 𝔣 Q) χ q.out (T q))
    {Δ : Type} [CommGroup Δ] [Fintype Δ] (π : PicO (condQ 𝔣 Q) →* Δ)
    (hπ : ∀ y, IsUnitOver l y → π (QuotientGroup.mk y) = 1) (δ : Δ) :
    (ι T₀)⁻¹ * ι (∑ᶠ q ∈ {q | π q⁻¹ = δ}, T q) ∈ (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).range := by
  classical
  have : IsCMField H.E := H.isCMField_hostE
  have : CharZero (AlgebraicClosure (FractionRing O)) := ι.charZero_iff ι.injective |>.1 inferInstance
  have : CharZero (FractionRing O) := RingHom.charZero (algebraMap _ (AlgebraicClosure (FractionRing O)))
  have : CharZero O := RingHom.charZero (algebraMap _ (FractionRing O))
  obtain ⟨τ₀, -⟩ := hD.1 H.φ₀
  let Ω := AlgebraicClosure H.K
  let _ : Algebra H.K ℂ := ((φ τ₀).comp (algebraMap H.K H.E)).toAlgebra
  let j : Ω →ₐ[H.K] ℂ := IsAlgClosed.lift
  have hj : ∀ x : H.K, j.toRingHom (algebraMap H.K Ω x) = φ τ₀ x := j.commutes
  obtain ⟨art, ha⟩ := hA H.K Ω
  obtain ⟨ρ, hρ, hg⟩ := hG R H I φ s κ 𝔣 χ hD Ω j.toRingHom τ₀ hj art ha T₀ hT₀ h0 Q hQ inferInstance T hT
  generalize j.toRingHom = j at hj hρ hg
  have := Fintype.ofFinite (PicO (condQ 𝔣 Q))
  obtain ⟨z, hz, hfix⟩ := exists_fixed j (fun δ => (∑ᶠ q ∈ {q | π q⁻¹ = δ}, T q) / T₀) (fun r => ρ (r.comp π)) (fun r => by
    rw [hρ, finsum_eq_sum_of_fintype, ← Finset.sum_fiberwise Finset.univ (fun q => π q⁻¹), Finset.sum_div]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [show {q | π q⁻¹ = δ} = ↑(Finset.univ.filter fun q => π q⁻¹ = δ) by ext; simp, finsum_mem_coe_finset,
      ← mul_div_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [← (Finset.mem_filter.1 hq).2, map_inv, map_inv, Units.val_inv_eq_inv_val, map_inv₀, MonoidHom.comp_apply]) δ
  obtain ⟨v, A, hv, hA', hτ⟩ := exists_inertia (K := H.K) hk hl hO (ι.comp j) fun x => by
    rw [RingHom.comp_apply, hj]
    exact hE _ _
  have hfin := hT₀.1
  have hval : ∀ y, lamF s χ y ∈ (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).fieldRange.comap ι := fun y => by
    refine mul_mem (finPart_mem hD.2.2.2.2.2.2.2.1 (condQ_ne_bot hD.2.2.2.2.1.1 ∅)
      (OrderUnits.finPart_eq_one H.E I φ hD.1 s κ 𝔣 ∅ χ hU hD.2.2.2.2.1 (fun _ h => absurd h (Finset.notMem_empty _))
        hD.2.2.2.2.2) _ hE S hS y) ?_
    rw [Complex.ofReal_pow]
    exact pow_mem (modF_mem _ y) s
  rw [mul_comm, ← div_eq_mul_inv, ← map_div₀, ← hz]
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun τ => ?_
  obtain ⟨g, hgI, hgτ⟩ := hτ τ
  have hfx : ∀ x : Ω, ι (j x) ∈ (algebraMap (FractionRing O) (AlgebraicClosure (FractionRing O))).range → g x = x :=
    fun x ⟨y, hy⟩ => (ι.comp j).injective ((hgτ x).trans (by rw [RingHom.comp_apply, ← hy, τ.commutes]))
  obtain ⟨x, hx, hax⟩ := (ha.ine v A hA' _).2 ⟨g⁻¹, inv_mem hgI, rfl⟩
  refine (hgτ z).symm.trans (congrArg (ι.comp j) (hfix g.toRingEquiv fun r => ?_))
  refine (hg g (fun x τ y h => hfx x (h ▸ hE _ _)) (fun x y h => hfx x (h ▸ hval y)) (single v x) hax (r.comp π)).trans ?_
  rw [MonoidHom.comp_apply, hπ _ (isUnitOver_up hv hx), map_one, Units.val_one, map_one, inv_one, one_mul]
  rfl
