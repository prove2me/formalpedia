-- Prove2me | solution 1 for GlobalTheory.BCT.Peel.levOp_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:04:40.069134+00:00
-- url     : https://prove2.me/submissions/f1f11c0e-ff39-4395-9402-916097c93b09

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_55.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfIsOpen
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexProd
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_95.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnMapOfInjective
import Definitions.hex_15.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrOnOfNotFinite
import Theorems.hex_e9.hex_10.Thm_GlobalTheory_BCT_LevOpTmul_levOp_apply
import Theorems.hex_37.hex_1f.Thm_GlobalTheory_BCT_LevOpTmul_term_mk
import Theorems.hex_d4.hex_bc.Thm_GlobalTheory_BCT_Peel_exists_split
import Theorems.hex_60.hex_db.Thm_GlobalTheory_BCT_Peel_mk_eq_iff
import Theorems.hex_a0.hex_f2.Thm_GlobalTheory_TwTrLin_mem_fixed_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.Peel
variable {G H V W : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
variable (ι : H →* G) (r : G →* H) (hr : ∀ h, r (ι h) = h) (hc : ∀ x ∈ r.ker, ∀ h, Commute x (ι h))
  {U : Subgroup G} {K : Subgroup H} (hK1 : ∀ k ∈ K, ι k ∈ U) (hK2 : ∀ k ∈ U, r k ∈ K)
include hr hc hK1 hK2
theorem solution (ρ : Representation ℂ G V) (U₀ : Subgroup G) (K₀ : Subgroup H) (h0 : K.relIndex K₀ ≠ 0)
    (F : G → ℂ) (a : H → ℂ) (b : r.ker → ℂ) (hF : ∀ h (x : r.ker), F (ι h * x) = a h * b x)
    (hFr : ∀ k ∈ U, ∀ x, F (x * k) = F x) (har : ∀ k ∈ K, ∀ x, a (x * k) = a x)
    (hbr : ∀ k ∈ U.subgroupOf r.ker, ∀ x, b (x * k) = b x)
    (ha : {q : H ⧸ K | a q.out ≠ 0}.Finite) (hb : {q : r.ker ⧸ U.subgroupOf r.ker | b q.out ≠ 0}.Finite)
    (v : V) (hv : v ∈ fixed ρ U) :
    levOp ρ U₀ U F LinearMap.id v = levOp (ρ.comp ι) K₀ K a LinearMap.id
      ((((U.relIndex U₀ : ℕ) : ℂ)⁻¹ * (K.relIndex K₀ : ℕ)) •
        levOp (ρ.comp r.ker.subtype) (U.subgroupOf r.ker) (U.subgroupOf r.ker) b LinearMap.id v) := by
  have hv' := (GlobalTheory.TwTrLin.mem_fixed_iff ρ U v).1 hv
  have t3 := LevOpTmul.term_mk ρ U F hFr v hv'
  have t1 : ∀ g : H, a (g : H ⧸ K).out = a g := fun g => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
    rw [hk, har _ k.2]
  have t2 : ∀ g : r.ker, b (g : r.ker ⧸ U.subgroupOf r.ker).out = b g := fun g => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (U.subgroupOf r.ker) g
    rw [hk, hbr _ k.2]
  let e : (H ⧸ K) × (r.ker ⧸ U.subgroupOf r.ker) → G ⧸ U := fun p => ((ι p.1.out * (p.2.out : r.ker) : G) : G ⧸ U)
  have he : Function.Injective e := by
    intro p q h
    have := (mk_eq_iff ι r hr hc hK1 hK2 _ _ _ _).1 h
    simp only [QuotientGroup.out_eq'] at this
    exact Prod.ext this.1 this.2
  have h0' : ((K.relIndex K₀ : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
  rw [LevOpTmul.levOp_apply _ K₀ K a _ ha.toFinset (fun q hq => by simpa using hq),
    LevOpTmul.levOp_apply _ _ _ b _ hb.toFinset (fun q hq => by simpa using hq),
    LevOpTmul.levOp_apply ρ _ _ _ _ ((ha.toFinset ×ˢ hb.toFinset).image e) ?_,
    Finset.sum_image (fun p _ q _ h => he h), Finset.sum_product]
  · simp only [LinearMap.id_apply, Subgroup.relIndex_self, Nat.cast_one, inv_one, one_smul, map_smul, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [e]
    rw [(t3 _).1, (t3 _).2, hF, map_mul]
    simp only [smul_smul]
    congr 1
    field_simp
  · intro q hq
    obtain ⟨x, hx⟩ := exists_split ι r hr q.out
    refine Finset.mem_image.2 ⟨((r q.out : H ⧸ K), (x : r.ker ⧸ U.subgroupOf r.ker)), ?_, ?_⟩
    · simp only [Finset.mem_product, Set.Finite.mem_toFinset, Set.mem_setOf_eq, t1, t2]
      rw [hx, hF] at hq
      exact mul_ne_zero_iff.1 hq
    · conv_rhs => rw [← QuotientGroup.out_eq' q, hx]
      exact (mk_eq_iff ι r hr hc hK1 hK2 _ _ _ _).2 ⟨QuotientGroup.out_eq' _, QuotientGroup.out_eq' _⟩
