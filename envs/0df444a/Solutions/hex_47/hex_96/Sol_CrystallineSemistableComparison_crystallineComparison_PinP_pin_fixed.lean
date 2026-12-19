-- Prove2me | solution 1 for CrystallineSemistableComparison.crystallineComparison.PinP.pin_fixed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T14:37:16.297734+00:00
-- url     : https://prove2.me/submissions/de96b64c-0b86-43b2-a71c-7a6c6af405fe

import Definitions.hex_a0.hex_4a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_TeichDvd
import Definitions.hex_dd.hex_f6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_IsMuMmG
import Definitions.hex_f7.hex_c9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PhiAIter
import Definitions.hex_24.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_MuNu
import Definitions.hex_45.hex_d6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_MapFrobW
import Definitions.hex_05.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_FrobeniusNormBounds_NormLLtOne
import Definitions.hex_df.hex_9e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_PinFixed
import Theorems.hex_db.hex_85.Thm_CrystallineSemistableComparison_Pb_G3_w_fix
import Theorems.hex_25.hex_3a.Thm_CrystallineSemistableComparison_Pb_G3_w_phi
import Theorems.hex_c9.hex_14.Thm_CrystallineSemistableComparison_Pb_fac_ex
import Theorems.hex_f9.hex_3e.Thm_CrystallineSemistableComparison_crystallineComparison_PinP_teich_dvd
import Definitions.hex_1f.hex_58.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusWittActions_MuMor
import Definitions.hex_4c.hex_ad.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_GenMuNu
import Definitions.hex_ca.hex_8f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_FrobeniusIteratePoint
import Theorems.hex_4c.hex_02.Thm_CrystallineSemistableComparison_Pb_Mid_frobenius_iterate_point
import Theorems.hex_74.hex_cb.Thm_CrystallineSemistableComparison_IterG_gen_mu_nu
import Definitions.hex_b5.hex_79.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_TUnit
import Definitions.hex_6f.hex_4c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_FrobeniusFactorisation_PullT
import Definitions.hex_14.hex_ea.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_TeichmullerRootsUnity_RootsUnityPullback_MmPull
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_d1.hex_87.Thm_CrystallineSemistableComparison_crystallineComparison_PinP_isMu_mmG

/- Private copy of CrystallineSemistableComparison.Pb.Mid.mu_nu with its own proof. -/
noncomputable section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison.PAlg
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Mid
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
open CrystallineSemistableComparison.Pb.Mid
private theorem _root_.CrystallineSemistableComparison.Pb.Mid.mu_nu (r : Res l K) (N : ℕ) (hT : TeichmullerCongruence r N) (M : Model l K) (n j : ℕ)
    (x : B.Hc (B.schFn M.p) (okToOC l K) true n j) :
    mu r M n j hT (nu r M n j hT x) = (⇑(B.phiHc (B.schFn M.p) (okToOC l K) n j))^[N] x := by
  unfold mu nu muMor nuMor mIn mOut B.phiHc B.phiMorC phiP phiA
  exact IterG.gen_mu_nu (b := B.bs l true n) (ht := rfl) (F := B.schFn M.p) (κ := B.κb (okToOC l K) true n) (κ' := κm r n)
    ((base l).cris n) _ (B.phiPt (B.schFn M.p) (okToOC l K) n) _ _ N _ (ptIn (B.schFn M.p) n hT) _ _ _ (ptOut (B.schFn M.p) n hT) _ _
    (fun B₀ y => (frobenius_iterate_point (B.schFn M.p) (okToOC l K) n N B₀ y (l_zero y.1.1)).symm) j x
end

/- Private copy of CrystallineSemistableComparison.crystallineComparison.PinP.mm_pull with its own proof. -/
noncomputable section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison CrystallineSemistableComparison.crystallineComparison.PinP
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
open CrystallineSemistableComparison.crystallineComparison.PinP
private theorem _root_.CrystallineSemistableComparison.crystallineComparison.PinP.mm_pull (r : Res l K) (M : Model l K) (n j : ℕ) {N : ℕ} (hT : Pb.Mid.TeichmullerCongruence r N)
    (y : (Pb.HSW r M j).M n) : (mm r M n hT).pull j y = Pb.Mid.mu r M n j hT (Pb.bW r M n j y) :=
  (CrystallineSemistableComparison.P.pull_comp (Pb.bWMor r M n) (Pb.Mid.muMor r M n hT) j y).1
end

/- Private copy of CrystallineSemistableComparison.crystallineComparison.PinP.pin_of with its own proof. -/
noncomputable section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
open CrystallineSemistableComparison.crystallineComparison CrystallineSemistableComparison.crystallineComparison.PinP
private theorem _root_.CrystallineSemistableComparison.crystallineComparison.PinP.pin_of (r : Res l K) {N : ℕ} (hT : Pb.Mid.TeichmullerCongruence r N) (F : Pb.Fac r N) (M : Model l K) (j : ℕ)
    (hβ : ∀ (y : Pb.LW r M j) n, levH (F.β M j ((1 : Pb.AW r) ⊗ₜ y)) n = Pb.Mid.mu r M n j hT (Pb.bW r M n j (y.1 n))) :
    Pin F M j := fun n =>
  ⟨PinP.mm r M n hT, PinP.isMu_mmG r M n hT, fun y => (hβ y n).trans (PinP.mm_pull r M n j hT (y.1 n)).symm⟩
end

/- Private copy of CrystallineSemistableComparison.crystallineComparison.PinP.pin_lev with its own proof. -/
noncomputable section
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
open CrystallineSemistableComparison.crystallineComparison CrystallineSemistableComparison.crystallineComparison.PinP
private theorem _root_.CrystallineSemistableComparison.crystallineComparison.PinP.pin_lev (r : Res l K) {N : ℕ} (hT : Pb.Mid.TeichmullerCongruence r N) (F : Pb.Fac r N) (hF : Pb.Pinned r hT F)
    (M : Model l K) (hM : M.Sm) (j : ℕ) (y : Pb.LW r M j) (n : ℕ) :
    levH (F.β M j ((1 : Pb.AW r) ⊗ₜ y)) n = Pb.Mid.mu r M n j hT (Pb.bW r M n j (y.1 n)) := by
  refine (congrArg (fun w => levH w n) ((hF M hM j).2 ((1 : Pb.AW r) ⊗ₜ y))).trans ?_
  change Pb.Mid.mu r M n j hT ((1 : Pb.AW r) • Pb.bW r M n j (y.1 n)) = _
  exact congrArg (Pb.Mid.mu r M n j hT) (one_smul _ _)
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.crystallineComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.crystallineComparison
namespace PinP
theorem _root_.solution (r : Res l K) [FiniteDimensional ℚ_[l] K] (f : ℕ) (hf : 0 < f) :
    ∃ N : ℕ, f ∣ N ∧ Pb.Mid.TeichmullerCongruence r N ∧ ∃ F : Pb.Fac r N, ∀ M : Model l K, M.Sm → ∀ j, Pin F M j := by
  obtain ⟨N, hfN, hT⟩ := PinP.teich_dvd r f hf
  obtain ⟨F, hF⟩ := Pb.fac_ex r hT (fun M n j x => Pb.Mid.mu_nu r N hT M n j x) (Pb.G3.w_phi r) (fun g w => Pb.G3.w_fix r g w)
  exact ⟨N, hfN, hT, F, fun M hM j => PinP.pin_of r hT F M j fun y n => PinP.pin_lev r hT F hF M hM j y n⟩
end PinP
end CrystallineSemistableComparison.crystallineComparison
/- File-local marks: they keep these theorems out of the premise index written with the .olean, are not exported and change no statement or proof. -/
set_option allowUnsafeReducibility true in
attribute [local instance_reducible] _root_.CrystallineSemistableComparison.Pb.Mid.mu_nu
  _root_.CrystallineSemistableComparison.crystallineComparison.PinP.mm_pull
  _root_.CrystallineSemistableComparison.crystallineComparison.PinP.pin_of
  _root_.CrystallineSemistableComparison.crystallineComparison.PinP.pin_lev
  _root_.solution
