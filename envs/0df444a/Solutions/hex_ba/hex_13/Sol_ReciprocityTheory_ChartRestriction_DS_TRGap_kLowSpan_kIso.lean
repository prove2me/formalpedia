-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.kLowSpan_kIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:24:16.042543+00:00
-- url     : https://prove2.me/submissions/b3077560-6fb7-4e25-a8b3-74b6a9eb7ee9

import Definitions.hex_39.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFCoreA
import Definitions.hex_9a.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Unique
import Definitions.hex_3e.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_CompactLoweringSpanDiagStable
import Theorems.hex_0a.hex_86.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_compactLoweringSpan_kStable
import Theorems.hex_b3.hex_f4.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kRel
import Theorems.hex_67.hex_39.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kSpan_eq_top
import Theorems.hex_be.hex_d2.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_kUnit
import Theorems.hex_90.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_exists_equiv
import Theorems.hex_50.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_kHighest
import Theorems.hex_5d.hex_78.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_kRel_map
import Theorems.hex_54.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_kSpan_stable
import Theorems.hex_f0.hex_c0.Thm_ReciprocityTheory_ChartRestriction_DS_HW_uq_mem_kSpan
import Theorems.hex_95.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_kLowSpan_le
import Theorems.hex_d8.hex_bb.Thm_ReciprocityTheory_ChartRestriction_DS_self_mem_kLowSpan


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    {F : Fin n → Fin n → Module.End ℂ M} (hR : Formalism.REAL.KRel ε F) (hU : Formalism.REAL.KUnit ε F)
    {γ : Fin n → ℝ} {z : M} (hz : IsKHWVec ε F γ z) (hz0 : z ≠ 0)
    (hfin : FiniteDimensional ℂ (kLowSpan ε F z)) (T : S7.KType ε γ) :
    IsKStableSub ε F (kLowSpan ε F z) ∧
      ∃ φ : kLowSpan ε F z ≃ₗ[ℂ] T.V,
        (∀ a b, ε a = ε b → ∀ v w : kLowSpan ε F z, (w : M) = F a b v →
          φ w = T.dτ (Matrix.single a b 1) (φ v)) ∧
        φ ⟨z, self_mem_kLowSpan (ε := ε) (E := F) z⟩ = T.w := by
  classical
  set S := kLowSpan ε F z with hSdef
  have hS : IsKStableSub ε F S := compactLoweringSpan_kStable hR hz
  refine ⟨hS, ?_⟩
  let G : Fin n → Fin n → Module.End ℂ S := fun a b =>
    if h : ε a = ε b then (F a b).restrict (p := S) (q := S) (hS a b h) else 0
  have hGapp : ∀ a b, ε a = ε b → ∀ v : S, ((G a b v : S) : M) = F a b v := by
    intro a b h v
    simp only [G, dif_pos h]
    rfl
  have hRG : Formalism.REAL.KRel ε G := by
    intro a b c d hab hcd
    refine LinearMap.ext fun v => Subtype.ext ?_
    have h := congrArg (fun X : Module.End ℂ M => X (v : M)) (hR a b c d hab hcd)
    simp only [LinearMap.sub_apply, Module.End.mul_apply] at h ⊢
    simp only [Submodule.coe_sub, hGapp a b hab, hGapp c d hcd]
    by_cases h1 : b = c <;> by_cases h2 : d = a
    · rw [if_pos h1, if_pos h2] at h ⊢
      simpa only [Submodule.coe_sub, hGapp a d (by rw [hab, h1, hcd]),
        hGapp c b (by rw [hcd, h2, hab])] using h
    · rw [if_pos h1, if_neg h2] at h ⊢
      simpa only [Submodule.coe_sub, LinearMap.zero_apply, Submodule.coe_zero,
        hGapp a d (by rw [hab, h1, hcd])] using h
    · rw [if_neg h1, if_pos h2] at h ⊢
      simpa only [Submodule.coe_sub, LinearMap.zero_apply, Submodule.coe_zero,
        hGapp c b (by rw [hcd, h2, hab])] using h
    · rw [if_neg h1, if_neg h2] at h ⊢
      simpa only [Submodule.coe_sub, LinearMap.zero_apply, Submodule.coe_zero] using h
  have hUG : Formalism.REAL.KUnit ε G := by
    intro a b hab x y
    rw [Submodule.coe_inner, Submodule.coe_inner, hGapp a b hab, hGapp b a hab.symm]
    exact hU a b hab x y
  let e : S ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Module.finrank ℂ S)) := (stdOrthonormalBasis ℂ S).repr
  let G' : Fin n → Fin n → Module.End ℂ (EuclideanSpace ℂ (Fin (Module.finrank ℂ S))) :=
    fun a b => LinearEquiv.conjRingEquiv e.toLinearEquiv (G a b)
  have hG'app : ∀ a b y, G' a b y = e (G a b (e.symm y)) := fun a b y => rfl
  have hRG' : Formalism.REAL.KRel ε G' :=
    HW.uq_kRel_map ε G (LinearEquiv.conjRingEquiv e.toLinearEquiv).toRingHom hRG
  have hUG' : Formalism.REAL.KUnit ε G' := by
    intro a b hab x y
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    simp only [hG'app, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.inner_map_map]
    exact hUG a b hab x y
  set z0 : S := ⟨z, self_mem_kLowSpan (ε := ε) (E := F) z⟩ with hz0def
  have hGe : ∀ a b, ε a = ε b → ∀ s : S, G' a b (e s) = e (G a b s) := by
    intro a b _ s
    rw [hG'app, LinearIsometryEquiv.symm_apply_apply]
  have hw' : Formalism.REAL.KHighest ε G' γ (e z0) := by
    refine ⟨fun a => ?_, fun a b hab he => ?_⟩
    · rw [hGe a a rfl, ← map_smul]
      congr 1
      exact Subtype.ext ((hGapp a a rfl z0).trans (hz.1 a))
    · rw [hGe a b he, ← map_zero e]
      congr 1
      exact Subtype.ext ((hGapp a b he z0).trans (hz.2 a b hab he))
  have hw0' : e z0 ≠ 0 := by
    intro h
    apply hz0
    exact congrArg Subtype.val (e.injective (h.trans e.map_zero.symm))
  have hTw0 : T.w ≠ 0 := by
    intro h
    have := T.w_norm
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have htop : Formalism.REAL.kSpan ε G' (e z0) = ⊤ := by
    set P := Formalism.REAL.kSpan ε G' (e z0) with hP
    let Q : Submodule ℂ M := (P.comap e.toLinearEquiv.toLinearMap).map S.subtype
    have hQ : IsKStableSub ε F Q := by
      rintro a b hab v ⟨s, hs, rfl⟩
      refine ⟨G a b s, ?_, hGapp a b hab s⟩
      show e (G a b s) ∈ P
      rw [← hGe a b hab s]
      exact HW.uq_kSpan_stable ε G' (e z0) a b hab _ hs
    have hzQ : z ∈ Q := ⟨z0, HW.uq_mem_kSpan ε G' (e z0), rfl⟩
    have hle := kLowSpan_le (E := F) hQ hzQ
    have hall : ∀ s : S, e s ∈ P := by
      intro s
      obtain ⟨s', hs', hss⟩ := hle s.2
      have : s' = s := Subtype.ext hss
      subst this
      exact hs'
    rw [eq_top_iff]
    intro y _
    rw [← e.apply_symm_apply y]
    exact hall _
  obtain ⟨φ0, hφ0, hφ0w⟩ := HW.uq_exists_equiv ε (HW.kunits T) G' γ T.w (e z0) (HW.KType.kRel T) hRG'
    (HW.KType.kUnit T) hUG' (HW.uq_kHighest T) hw' hTw0 hw0' (HW.KType.kSpan_eq_top T) htop
  refine ⟨e.toLinearEquiv.trans φ0.symm, ?_, ?_⟩
  · intro a b hab v w hw
    have hw2 : w = G a b v := Subtype.ext (hw.trans (hGapp a b hab v).symm)
    subst hw2
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
    show φ0.symm (e (G a b v)) = HW.kunits T a b (φ0.symm (e v))
    rw [← hGe a b hab v, LinearEquiv.symm_apply_eq, hφ0 a b hab, LinearEquiv.apply_symm_apply]
  · rw [LinearEquiv.trans_apply, LinearEquiv.symm_apply_eq]
    exact hφ0w.symm
end ReciprocityTheory.ChartRestriction.DS.TRGap
