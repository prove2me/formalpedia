-- Prove2me | solution 1 for P2M_Formalism_MainNotions_flipOneThree_Pf_cc_CCL__b1430385bc68
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:21:21.432396+00:00
-- url     : https://prove2.me/submissions/b8b29263-82d3-4d62-92d4-8ac301b7e0ec

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Theorems.hex_56.hex_c1.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_mem_scale
import Theorems.hex_1f.hex_22.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_one
import Theorems.hex_0f.hex_73.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_bil
import Theorems.hex_bd.hex_b7.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_dual
import Theorems.hex_2a.hex_41.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_latE
import Theorems.hex_20.hex_59.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_tgt_le
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_fa.hex_74.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_p_zpow
import Theorems.hex_7b.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_ne
import Theorems.hex_cb.hex_f1.Thm_Formalism_MainNotions_flipOneThree_Pf_mem_scale_scale
import Theorems.hex_28.hex_5b.Thm_Formalism_MainNotions_flipOneThree_Pf_scale_mono
import Theorems.hex_b5.hex_70.Thm_Formalism_MainNotions_flipOneThree_Pf_scale_scale_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
variable {X₁ X₂ X : Fin n' → Fin (m + 1) → ℤ}
variable {R}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {abelian₂ : Vsp R.Kf X₁ →ₗ[R.Kf] Vsp R.Kf X₂ →ₗ[R.Kf] Vsp R.Kf X} (hμ : IntB R abelian₂)
    (hA : Ar 1 X = Ar 1 X₁ + Ar 1 X₂) (hdom : IsDominant X₂) (hE : Elast X₂ = -Ar 1 X₂) (d : ℕ)
    (hd : Ar 1 X₂ = d) (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e) (y : Vsp R.Kf X₂)
    (hy1 : ((algebraMap R.O R.Kf R.w * algebraMap R.O R.Kf R.w) ^ Ar 1 X₂) • y ∈ HL (O := R.O) R.ι R.σ X₂ e.tgt)
    (hy2 : y ∈ Re p R.ι R.σ R.w 1 X₂ e) (t c₂ : ℕ) (hc : 2 * d ≤ c₂) :
    ∀ g ∈ CCL' R X t c₂ e, ((p : R.Kf) ^ (Ar 1 X - Ar 1 X₁)) • (g ∘ₗ abelian₂.flip y) ∈ CCL' R X₁ t (c₂ - 2 * d) e := by
  intro g hg
  obtain ⟨⟨h1, h2⟩, h3⟩ := hg
  set ω : R.Kf := algebraMap R.O R.Kf R.w with hω
  have hw : ω ≠ 0 := R.w_ne
  have hsub : Ar 1 X - Ar 1 X₁ = d := by rw [hA, hd]; ring
  rw [hsub, R.p_zpow, ← hω]
  have hww : (ω * ω) ^ Ar 1 X₂ = ω ^ (2 * (d : ℤ)) := by
    rw [hd, ← pow_two, ← zpow_natCast ω 2, ← zpow_mul]
    norm_num
  rw [hww] at hy1
  have hy1' : y ∈ scale (ω ^ (-(2 * (d : ℤ)))) (HL (O := R.O) R.ι R.σ X₂ e.tgt) := by
    refine (cc_mem_scale (zpow_ne_zero _ hw)).2 ?_
    rw [zpow_neg, inv_inv]
    exact hy1
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hT : ∀ v ∈ HL (O := R.O) R.ι R.σ X₁ e.tgt,
        abelian₂.flip y v ∈ scale (1 * ω ^ (-(2 * (d : ℤ)))) (HL (O := R.O) R.ι R.σ X e.tgt) := fun v hv =>
      cc_bil abelian₂ (hμ _ (cc_latE R e he).2.2) (cc_one hv) hy1'
    have h := cc_dual (c := ω ^ (2 * (d : ℤ))) (abelian₂.flip y) (mul_ne_zero one_ne_zero (zpow_ne_zero _ hw)) hT h1
    rw [one_mul, ← zpow_add₀ hw, ← zpow_add₀ hw,
      show 2 * (d : ℤ) + -(t : ℤ) + -(2 * (d : ℤ)) = -(t : ℤ) by ring] at h
    exact h
  · have hT : ∀ v ∈ HLe p R.ι R.σ R.w X₁ e,
        abelian₂.flip y v ∈ scale (1 * ω ^ (-Ar 1 X₂)) (HLe p R.ι R.σ R.w X e) := fun v hv =>
      cc_bil abelian₂ (hμ _ (cc_latE R e he).2.1) (cc_one hv) hy2
    have h := cc_dual (c := ω ^ (2 * (d : ℤ))) (abelian₂.flip y) (mul_ne_zero one_ne_zero (zpow_ne_zero _ hw)) hT h2
    rw [one_mul, ← zpow_add₀ hw, ← zpow_add₀ hw,
      show 2 * (d : ℤ) + -Ar 1 X + -Ar 1 X₂ = -Ar 1 X₁ by rw [hA, hd]; ring] at h
    exact h
  · refine SetLike.mem_coe.2 ((Submodule.mem_iInf _).2 fun e' => (Submodule.mem_iInf _).2 fun hc' => ?_)
    have h4 := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (SetLike.mem_coe.1 h3) e') hc'
    have h5 := scale_scale_mem h4
    have hy3 : y ∈ scale (ω ^ (-(2 * (d : ℤ))) * ω ^ (-Ar 1 X₂)) (HLe p R.ι R.σ R.w X₂ e') := by
      apply scale_scale_mem
      refine scale_mono _ (cc_tgt_le hdom hE e' hc'.1) ?_
      rw [hc'.2.1]
      exact hy1'
    have hT : ∀ v ∈ HLe p R.ι R.σ R.w X₁ e',
        abelian₂.flip y v ∈ scale (1 * (ω ^ (-(2 * (d : ℤ))) * ω ^ (-Ar 1 X₂))) (HLe p R.ι R.σ R.w X e') := fun v hv =>
      cc_bil abelian₂ (hμ _ (cc_latE R e' hc'.1).2.1) (cc_one hv) hy3
    have h := cc_dual (c := ω ^ (2 * (d : ℤ))) (abelian₂.flip y)
      (mul_ne_zero one_ne_zero (mul_ne_zero (zpow_ne_zero _ hw) (zpow_ne_zero _ hw))) hT h5
    apply mem_scale_scale
    rw [one_mul, ← zpow_add₀ hw, ← zpow_add₀ hw, ← zpow_add₀ hw, ← zpow_add₀ hw] at h
    rw [← zpow_add₀ hw]
    have e1 : 2 * (d : ℤ) + ((c₂ : ℤ) + -Ar 1 X) + (-(2 * (d : ℤ)) + -Ar 1 X₂) =
        ((c₂ - 2 * d : ℕ) : ℤ) + -Ar 1 X₁ := by
      rw [hA, hd, Nat.cast_sub hc]
      push_cast
      ring
    rw [e1] at h
    exact h
end Formalism.MainNotions.flipOneThree.Pf
