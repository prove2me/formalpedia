-- Prove2me | solution 1 for GlobalTheory.St.WittT.wittExists_holds
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:58:35.890905+00:00
-- url     : https://prove2.me/submissions/deeb338f-2660-4073-b5fd-38627e50b181

import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_4c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardGluedMiddleLatticesEqPowPrimeSubOne
import Definitions.hex_a0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardGluedMiddleLatticesEqPowPrimeSubOneStatement
import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_c3.hex_85.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittExtensionTheorem
import Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
import Definitions.hex_db.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_WittExistsHolds
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Theorems.hex_2c.hex_7d.Thm_GlobalTheory_St_WittT_gram_mkFr
import Theorems.hex_22.hex_cf.Thm_GlobalTheory_St_WittT_gstd_swp
import Theorems.hex_ff.hex_d5.Thm_GlobalTheory_St_WittT_hypF_zmOf
import Theorems.hex_3d.hex_05.Thm_GlobalTheory_St_WittT_witt_family
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
noncomputable section
namespace Formalism.MainNotions.S.Inh
section Comparison₂
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
private theorem portHelper5e0b86a37b0b (D : D7) (x : D.host.E) : star x = D.host.conj x := by
  haveI : IsCMField D.host.E := D.host.der.cm
  have hc : D.host.conj = (IsCMField.complexConj D.host.E).restrictScalars ℚ := by
    have hg := (D.host.der.conj_iff D.host.φ₀ ((IsCMField.complexConj D.host.E).restrictScalars ℚ)).1
      (fun y => IsCMField.complexEmbedding_complexConj _ D.host.φ₀ y)
    show D.host.gal.symm _ = _
    rw [← hg, MulEquiv.symm_apply_apply]
  rw [hc]
  rfl
end Comparison₂
end Formalism.MainNotions.S.Inh
end
end


section
noncomputable section
namespace Formalism.MainNotions.S.Inh
section Comparison₂
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
private theorem portHelper0762e475a432 (D : D7) (u : D.what₂.Word) :
    (VS D).hT (D.zmOf u) (D.zmOf u) = -((Tu D u : ℕ) : D.host.E) := by
  have hc : D.cOf u ≠ 0 := D.cOf_ne u
  have hcc : D.host.conj (D.cOf u) ≠ 0 := by
    intro h; apply hc; rw [← Formalism.MainNotions.S.Inh.portHelper5e0b86a37b0b] at h; exact star_eq_zero.1 h
  have hq := D.cOf_eq u
  have hsp : D.sp.T = (D.mem D.u₀).A.T := D.sp_T
  have hz : (VS D).hT D.sp.zm D.sp.zm = -((D.mem D.u₀).A.T : D.host.E) := by
    have h0 : (VS D).hT D.sp.zm D.sp.zm = -(D.sp.T : D.host.E) := D.sp.zm_norm
    rw [h0, hsp]
  show (VS D).hT ((D.cOf u)⁻¹ • D.sp.zm) ((D.cOf u)⁻¹ • D.sp.zm) = _
  rw [LinearMap.map_smulₛₗ₂, map_smul, hz, ← hq]
  simp only [Tu, smul_eq_mul, starRingEnd_apply, star_inv₀, Formalism.MainNotions.S.Inh.portHelper5e0b86a37b0b]
  field_simp
  <;> ring
end Comparison₂
end Formalism.MainNotions.S.Inh
end
end


section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
namespace GlobalTheory.St.WittT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Witt
variable {D : D7}
private theorem portHelperb41d1d9e6b51 {ι : Type} [Fintype ι] [DecidableEq ι] (v d : ι → (VS D).V) (c : ι → D.host.E)
    (hc : ∀ j, c j ≠ 0) (hd : ∀ i j, (VS D).hT (d j) (v i) = if i = j then c j else 0) :
    LinearIndependent D.host.E v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  have h := congrArg ((VS D).hT (d j)) hg
  simp only [map_sum, map_smul, map_zero, hd, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at h
  exact (mul_eq_zero.1 h).resolve_right (hc j)
end Witt
end GlobalTheory.St.WittT
end
end


section
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
namespace GlobalTheory.St.WittT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Witt
variable {D : D7}
private theorem portHelper985a1c276556 (e f : Fin D.R.rS → (VS D).V) (z : (VS D).V) (T : D.host.E) (hT : T ≠ 0)
    (hG : ∀ i j, (VS D).hT (mkFr e f z i) (mkFr e f z j) = gstd T i j) :
    LinearIndependent D.host.E (mkFr e f z) := by
  refine GlobalTheory.St.WittT.portHelperb41d1d9e6b51 (mkFr e f z) (fun j => mkFr e f z (swp j)) (cstd T) ?_ ?_
  · rintro (a | a | ⟨⟩) <;> simp [cstd, hT]
  · intro i j
    rw [hG, gstd_swp]
end Witt
end GlobalTheory.St.WittT
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.St GlobalTheory.St.WittT
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem solution (D : D7) : WittExists D := by
  intro X u
  have hT : (((D.mem u).A.T : ℕ) : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 (D.mem u).A.T_prime.ne_zero
  have hGX := gram_mkFr X.eX X.fY (X.zu u) (((D.mem u).A.T : ℕ) : D.host.E) X.ee X.ff X.ef
    (fun a => (X.zu_orth u a).1) (fun a => (X.zu_orth u a).2) (X.zu_norm u)
  have hGR := gram_mkFr D.sp.hypE D.sp.hypF (D.zmOf u) (((D.mem u).A.T : ℕ) : D.host.E) D.sp.hyp_ee D.sp.hyp_ff
    D.sp.hyp_ef (fun a => (Formalism.MainNotions.S.Inh.tie_flag0 D u).z_orth a) (hypF_zmOf u) (Formalism.MainNotions.S.Inh.portHelper0762e475a432 D u)
  obtain ⟨g, hg, hgi⟩ := witt_family (mkFr X.eX X.fY (X.zu u)) (mkFr D.sp.hypE D.sp.hypF (D.zmOf u))
    (GlobalTheory.St.WittT.portHelper985a1c276556 _ _ _ _ hT hGX) (GlobalTheory.St.WittT.portHelper985a1c276556 _ _ _ _ hT hGR) (fun i j => by rw [hGX, hGR])
  exact ⟨g, hg, fun a => hgi (Sum.inl a), fun a => hgi (Sum.inr (Sum.inl a)), hgi (Sum.inr (Sum.inr ()))⟩
