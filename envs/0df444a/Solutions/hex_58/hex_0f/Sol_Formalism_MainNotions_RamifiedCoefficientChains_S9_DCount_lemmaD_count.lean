-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount.lemmaD_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:51:15.613355+00:00
-- url     : https://prove2.me/submissions/6c8d4258-66f1-4721-9377-236927c844e8

import Mathlib
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_1b.hex_7f.Def_Formalism_TruncatedSeriesCounting_EtaDeterminantPolynomialIdentities
import Definitions.hex_87.hex_19.Def_Formalism_SharpRestriction_LevelLetterCocycles_LengthNeTopOfSmul
import Theorems.hex_fe.hex_29.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_length_ne_top_of_smul
import Theorems.hex_76.hex_b4.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_torsionFree_sat
import Theorems.hex_61.hex_2d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_red_mk
import Theorems.hex_44.hex_3b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_smul_Aql
import Theorems.hex_ce.hex_24.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_lc_smul_Aql
import Theorems.hex_bb.hex_8d.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_DCount_red_eq_zero
import Theorems.hex_27.hex_99.Thm_Formalism_KernelCokernelLengths_lemma_D_joint_form
import Theorems.hex_63.hex_33.Thm_Formalism_KernelCokernelLengths_torsion_kernel_sum_length
import Theorems.hex_0c.hex_e6.Thm_Formalism_TruncatedSeriesCounting_RamifiedCoefficientChains_length_pi_zero_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
open Module PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {R : Type} [AddCommGroup R] [Module O R]
variable [Module.Free O R] [Module.Finite O R]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
theorem _root_.solution (l : O) (hl0 : l ≠ 0) (hlm : l ∈ IsLocalRing.maximalIdeal O)
    (q : Module.End O R) (hq : IsNilpotent q) (R' : Submodule O R) (hR'q : ∀ x ∈ R', q x ∈ R')
    (m' : ℕ) (k : Fin m' → ℕ) (e : ↥R' ≃ₗ[O] ((j : Fin m') → Aq O (k j)))
    (he : ∀ (x : ↥R') (j : Fin m'), e ⟨q x, hR'q x x.2⟩ j = Ideal.Quotient.mk _ X * e x j)
    (c : ℕ) (hsat : ∀ z : R, ∀ t : ℕ, l ^ t • z ∈ R' → l ^ c • z ∈ R')
    (ρ : ℕ) (hρ : finrank O (R ⧸ satL l R') ≤ ρ) :
    Module.length O (R ⧸ (R' ⊔ LinearMap.range (q - l • (1 : Module.End O R)))) ≤
      ((ρ + c * m' : ℕ) : ℕ∞) * Module.length O (O ⧸ Ideal.span {l}) := by
  set R'' := satL l R' with hR''
  set π : Module.End O R := q - l • (1 : Module.End O R) with hπ
  have htf : ∀ (a : O) (z : R), a ≠ 0 → a • z = 0 → z = 0 := fun a z ha h =>
    (smul_eq_zero.mp h).resolve_left ha
  have hq'' : ∀ z ∈ R'', q z ∈ R'' := by
    rintro z ⟨t, ht⟩
    exact ⟨t, by rw [← map_smul]; exact hR'q _ ht⟩
  have hle : R' ≤ R'' := fun z hz => ⟨0, by simpa using hz⟩
  have hmap : R''.map π ≤ R'' := by
    rintro _ ⟨z, hz, rfl⟩
    simp only [hπ, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact R''.sub_mem (hq'' z hz) (R''.smul_mem l hz)
  have hc : ∀ z : ↥R'', (l ^ c • R''.subtype) z ∈ R' := fun z => by
    obtain ⟨t, ht⟩ := z.2
    exact hsat _ t ht
  let s : ↥R'' →ₗ[O] ↥R' := ((l ^ c) • R''.subtype).codRestrict R' hc
  let P : ((j : Fin m') → Aq O (k j)) →ₗ[O] ((j : Fin m') → Aql O (k j) c l) :=
    LinearMap.pi (fun j => (red (k j) c l).toLinearMap ∘ₗ LinearMap.proj j)
  let jm : ↥R'' →ₗ[O] ((j : Fin m') → Aql O (k j) c l) := P ∘ₗ e.toLinearMap ∘ₗ s
  let πB : Module.End O ((j : Fin m') → Aql O (k j) c l) :=
    LinearMap.pi (fun j : Fin m' =>
      (LinearMap.mulLeft O
        (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries O) ^ k j, PowerSeries.C (l ^ c)})
          ((PowerSeries.X : PowerSeries O) - PowerSeries.C l))).comp
        (LinearMap.proj (R := O) (φ := fun j : Fin m' =>
          PowerSeries O ⧸ Ideal.span {(PowerSeries.X : PowerSeries O) ^ k j, PowerSeries.C (l ^ c)}) j))
  have hPsurj : Function.Surjective (P ∘ₗ e.toLinearMap) := by
    intro b
    choose y hy using fun j => Ideal.Quotient.mk_surjective (b j)
    refine ⟨e.symm (fun j => Ideal.Quotient.mk _ (y j)), ?_⟩
    funext j
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, P,
      LinearMap.pi_apply, LinearMap.proj_apply, AlgHom.toLinearMap_apply]
    rw [red_mk]
    exact hy j
  have : Module.Finite O ((j : Fin m') → Aql O (k j) c l) :=
    Module.Finite.of_surjective _ hPsurj
  have hfin : Module.length O ((j : Fin m') → Aql O (k j) c l) ≠ ⊤ :=
    length_ne_top_of_smul (l ^ c) (pow_ne_zero _ hl0) (fun b => funext fun j => by
      simp only [Pi.smul_apply, Pi.zero_apply]; exact lc_smul_Aql _ _ _ _)
  have hker : LinearMap.ker jm = R'.comap R''.subtype := by
    ext z
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro h
      have hw : ∀ j, ∃ w : Aq O (k j), (e (s z)) j = (l ^ c) • w := fun j =>
        red_eq_zero _ _ _ _ (congrFun h j)
      choose w hw using hw
      have hsz : s z = (l ^ c) • e.symm w := by
        apply e.injective
        rw [map_smul, e.apply_symm_apply]
        funext j
        exact hw j
      have h2 : (l ^ c) • (z : R) = (l ^ c) • ((e.symm w : ↥R') : R) := congrArg Subtype.val hsz
      have h3 := htf (l ^ c) ((z : R) - ((e.symm w : ↥R') : R)) (pow_ne_zero _ hl0) (by rw [smul_sub, h2, sub_self])
      rw [sub_eq_zero] at h3
      convert (e.symm w).2 using 1
    · intro hz
      have hsz : s z = (l ^ c) • (⟨z, hz⟩ : ↥R') := Subtype.ext rfl
      funext j
      show red (k j) c l ((e (s z)) j) = 0
      rw [hsz, map_smul, Pi.smul_apply, map_smul]
      exact lc_smul_Aql _ _ _ _
  have hequiv : ∀ (x : ↥R'') (hx : π x ∈ R''), jm ⟨π x, hx⟩ = πB (jm x) := by
    intro x hx
    funext j
    have hs : s ⟨π x, hx⟩ = ⟨q (s x), hR'q _ (s x).2⟩ - l • s x := by
      apply Subtype.ext
      simp only [s, hπ, LinearMap.codRestrict_apply, LinearMap.smul_apply, Submodule.subtype_apply,
        LinearMap.sub_apply, Module.End.one_apply, Submodule.coe_sub, Submodule.coe_smul, map_smul]
      rw [smul_sub, smul_comm (l ^ c) l]
    show red (k j) c l ((e (s ⟨π x, hx⟩)) j) =
      Ideal.Quotient.mk _ ((PowerSeries.X : PowerSeries O) - PowerSeries.C l) * red (k j) c l ((e (s x)) j)
    rw [hs, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, he, map_sub, map_smul, map_mul, smul_Aql,
      map_sub, ← sub_mul]
    rfl
  have hJ := Formalism.KernelCokernelLengths.lemma_D_joint_form O R π R' R'' _ πB jm hle hmap hfin hker hequiv
  have hT := Formalism.KernelCokernelLengths.torsion_kernel_sum_length O l hl0 m' c k
  have := torsionFree_sat l hlm R'
  have : Module.Free O (R ⧸ R'') := Module.free_of_finite_type_torsion_free'
  let qb : Module.End O (R ⧸ R'') := R''.mapQ R'' q (fun z hz => hq'' z hz)
  have hpow : ∀ (N : ℕ) (z : R), (qb ^ N) (R''.mkQ z) = R''.mkQ ((q ^ N) z) := by
    intro N
    induction N with
    | zero => intro z; rfl
    | succ N ih => intro z; rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply]; rfl
  have hqb : IsNilpotent qb := by
    obtain ⟨N, hN⟩ := hq
    refine ⟨N, ?_⟩
    apply Submodule.linearMap_qext
    ext z
    simp only [LinearMap.comp_apply, hpow, hN, LinearMap.zero_apply, map_zero]
  have hrange : (LinearMap.range π).map R''.mkQ =
      LinearMap.range (qb - l • (1 : Module.End O (R ⧸ R''))) := by
    ext w
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨R''.mkQ z, by simp [qb, hπ]⟩
    · rintro ⟨w', rfl⟩
      induction w' using Submodule.Quotient.induction_on with | H z => ?_
      exact ⟨π z, ⟨z, rfl⟩, by simp [qb, hπ]⟩
  have hL := Formalism.TruncatedSeriesCounting.RamifiedCoefficientChains.length_pi_zero_bound O (R ⧸ R'') l hl0 qb hqb
  have hlen2 : Module.length O (R ⧸ (R'' ⊔ LinearMap.range π)) =
      (finrank O (R ⧸ R'') : ℕ∞) * Module.length O (O ⧸ Ideal.span {l}) := by
    rw [← (Submodule.quotientQuotientEquivQuotientSup R'' (LinearMap.range π)).length_eq, hrange, hL]
  calc _ ≤ _ := hJ
    _ ≤ _ := add_le_add (le_of_eq hlen2) hT
    _ ≤ _ := by
      rw [← add_mul]
      gcongr
      push_cast
      rw [mul_comm (m' : ℕ∞)]
      gcongr
end Formalism.MainNotions.RamifiedCoefficientChains.S9.DCount
