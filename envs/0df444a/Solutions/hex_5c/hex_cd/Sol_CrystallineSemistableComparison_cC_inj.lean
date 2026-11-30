-- Prove2me | solution 1 for CrystallineSemistableComparison.cC_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:01:49.155627+00:00
-- url     : https://prove2.me/submissions/d090e4b5-0873-472a-a13b-4ff051c47ec9

import Mathlib
import Definitions.hex_55.hex_29.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsPhi
import Definitions.hex_a8.hex_fc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PrepairingEtaleValue
import Definitions.hex_1e.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PhiAbs
import Definitions.hex_fc.hex_85.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PeriodMapZEqCast
import Theorems.hex_3f.hex_cb.Thm_CrystallineSemistableComparison_cC_toV
import Theorems.hex_80.hex_4d.Thm_CrystallineSemistableComparison_fac
import Theorems.hex_f5.hex_96.Thm_CrystallineSemistableComparison_gamma_act
import Theorems.hex_df.hex_f3.Thm_CrystallineSemistableComparison_gamma_smul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {G : Model l K → Prop}
  {D : Dat R} {C : PerC R} {I : Iso l K C.K₀}
variable {β : BMap G D} {β₁ : BPhi β}
variable (hF : R.Facts) (hC : C.Facts) (Fm : FMap G C I D β₁.pull)
variable (hL : D.Laws G) (E : EMap G D)
namespace CrystallineSemistableComparison
theorem _root_.solution (hE : EtSide G) (κ : PMap G D) (hInj : ComparisonInjectiveStrict) (P : Pre G R)
    (hP : ∀ M, G M → ∀ (a : D.Ch M) (n : ℕ) (v : M.T n) (φ : Module.Dual K (HdR M.q n)),
      P.c M n (M.toV n v) φ = gamma hF β κ a n (E.e a n v) φ)
    (M : Model l K) (n : ℕ) (hM : G M) {a : ℕ} (b : Module.Basis (Fin a) ℚ_[l] (M.V n)) (z : Fin a → C.C)
    (hz : ∀ f, ∑ i, z i * cC hF hC Fm hL E M n (b i) f = 0) : z = 0 := by
  have := Fm.fin M hM n
  obtain ⟨w, hw, hfac⟩ := Fm.fac (a0 hL M hM) hM n (Module.finBasis C.K₀ (I.D M n))
  let f : Module.Dual K (HdR M.q n) → ((D.H' (a0 hL M hM)).N n →+ R.B) := fun φ =>
    (AddMonoidHom.eval φ).comp ((gamma hF β κ (a0 hL M hM) n).comp (β.β' (a0 hL M hM) n).toAddMonoidHom)
  have hf : ∀ φ y, f φ y = gamma hF β κ (a0 hL M hM) n (β.β' (a0 hL M hM) n y) φ := fun _ _ => rfl
  have hFn : ∀ φ, GMod.Fn R (D.H' (a0 hL M hM)) n (f φ) := fun φ =>
    ⟨fun c y => by rw [hf, hf, map_smul, gamma_smul hF β κ hM],
     fun σ y => by rw [hf, hf, β.act' _ hM, gamma_act hF β κ hL hM]⟩
  have hc : ∀ (j n' : ℕ) (x : (D.H' (a0 hL M hM)).N n) (u : M.T n),
      β.β' (a0 hL M hM) n x = R.t ^ n' • E.e (a0 hL M hM) n u →
      β.β' (a0 hL M hM) n ((D.phi' (a0 hL M hM) n)^[j] x) = R.φ^[j] (R.t ^ n') • E.e (a0 hL M hM) n u := by
    intro j n' x u h
    induction j with
    | zero => simpa using h
    | succ j ih =>
      rw [Function.iterate_succ_apply', β.phi' _ hM, ih, hL.phi_smul, E.phi _ hM, Function.iterate_succ_apply']
  have relT : ∀ (u : M.T n) (φ : Module.Dual K (HdR M.q n)), P.c M n (M.toV n u) φ =
      ∑ s, C.ι (cC hF hC Fm hL E M n (M.toV n u) ((Module.finBasis C.K₀ (I.D M n)).coord s)) * w s (f φ) := by
    intro u φ
    obtain ⟨n', hn'⟩ := β.surj' (a0 hL M hM) hM n
    obtain ⟨x, hx⟩ := hn' (E.e (a0 hL M hM) n u)
    have h1 := hfac x (f φ) (hFn φ)
    rw [hf, hc Fm.k n' x u hx, gamma_smul hF β κ hM, ← hP M hM (a0 hL M hM)] at h1
    simp only [delta_key hF hC Fm hM hx, cC_toV hF hC Fm hL E hM (a0 hL M hM), map_mul, hC.ι_c, iP_apply] at h1 ⊢
    have hne : R.i (R.φ^[Fm.k] (R.t ^ n')) ≠ 0 := by
      rw [← hC.ι_c]; exact ((c_unit hF hC _ _).map C.ι).ne_zero
    apply mul_left_cancel₀ hne
    rw [h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have relV : ∀ (v : M.V n) (φ : Module.Dual K (HdR M.q n)), P.c M n v φ =
      ∑ s, C.ι (cC hF hC Fm hL E M n v ((Module.finBasis C.K₀ (I.D M n)).coord s)) * w s (f φ) := by
    intro v φ
    refine V_induction (p := fun v => P.c M n v φ =
      ∑ s, C.ι (cC hF hC Fm hL E M n v ((Module.finBasis C.K₀ (I.D M n)).coord s)) * w s (f φ)) v ?_ ?_ ?_
    · simp
    · intro z u
      have e1 : tmV M n z u = z • M.toV n u := by rw [toV_eq, smul_tmV, mul_one]
      rw [e1, P.lin, relT u φ, Finset.mul_sum, ← e1]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [cC_tmV hF hC Fm hL E hM, cC_toV hF hC Fm hL E hM (a0 hL M hM), map_mul, hC.ι_q]
      ring
    · intro x y hx hy
      rw [map_add, AddMonoidHom.add_apply, hx, hy, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => by rw [map_add, AddMonoidHom.add_apply, map_add, add_mul]
  have hz' := (hInj l K R G P hF hE M hM n).1 b (fun i => C.ι (z i)) (fun φ => by
    simp only [relV, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h := hz ((Module.finBasis C.K₀ (I.D M n)).coord s)
    calc ∑ i, C.ι (z i) * (C.ι (cC hF hC Fm hL E M n (b i) ((Module.finBasis C.K₀ (I.D M n)).coord s)) * w s (f φ))
        = C.ι (∑ i, z i * cC hF hC Fm hL E M n (b i) ((Module.finBasis C.K₀ (I.D M n)).coord s)) * w s (f φ) := by
          rw [map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by rw [map_mul]; ring
      _ = 0 := by rw [h, map_zero, zero_mul])
  funext i
  have h := congrFun hz' i
  exact hC.ι_inj (by simpa using h)
end CrystallineSemistableComparison
