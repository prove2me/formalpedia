-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.exists_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:46:36.264532+00:00
-- url     : https://prove2.me/submissions/d1535d83-dfee-4c3b-b2d8-aea8b7f321e4

import Mathlib
import Definitions.hex_9e.hex_1d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_FinDefs
import Definitions.hex_cd.hex_8d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ExistsLim
import Theorems.hex_72.hex_80.Thm_CrystallineSemistableComparison_Pb_Kap_ext_P
import Theorems.hex_09.hex_45.Thm_GroundTheory_PAdicHodge_IsAdicSum_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
set_option maxHeartbeats 1000000
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K} {S : LevSys R} {G : Model l K → Prop}
  {D : Dat R} {c1K : ∀ {M : Model l K}, D.Ch M → HdR M.q 2 → Prop}
namespace CrystallineSemistableComparison.Pb.Kap
theorem _root_.solution (hS : S.Good) (P : RhoSys S G D c1K) {M : Model l K} (a : D.Ch M) (hM : G M) (j : ℕ) :
    ∃ k : (D.H a).N j →+ (Module.Dual K (HdR M.q j) →+ R.P), ∀ m x f, P.ρ a j m x f → ∀ φ, (S.L m).toB (k x φ) = f φ := by
  classical
  let f : ∀ m, (D.H a).N j → (Module.Dual K (HdR M.q j) →+ (S.L m).B) :=
    fun m x => (P.ex a hM j m x).choose
  have hf : ∀ m x, P.ρ a j m x (f m x) := fun m x => (P.ex a hM j m x).choose_spec
  have hcomp : ∀ m x φ, S.dB m (f (m + 1) x φ) = f m x φ := by
    intro m x φ
    have e := P.uniq a hM j m x _ _ (P.lev a hM j m x _ (hf (m + 1) x)) (hf m x)
    exact congrArg (fun g => g φ) e
  have hlim : ∀ x φ, ∃! z : R.P, ∀ m, (S.L m).toB z = f m x φ :=
    fun x φ => hS.cpl (fun m => f m x φ) (fun m => hcomp m x φ)
  let k0 : (D.H a).N j → Module.Dual K (HdR M.q j) → R.P := fun x φ => (hlim x φ).exists.choose
  have hk0 : ∀ x φ m, (S.L m).toB (k0 x φ) = f m x φ := fun x φ => (hlim x φ).exists.choose_spec
  have haddφ : ∀ x φ ψ, k0 x (φ + ψ) = k0 x φ + k0 x ψ := by
    intro x φ ψ
    apply ext_P hS
    intro m
    rw [map_add, hk0, hk0, hk0, map_add]
  have haddx : ∀ x y φ, k0 (x + y) φ = k0 x φ + k0 y φ := by
    intro x y φ
    apply ext_P hS
    intro m
    rw [map_add, hk0, hk0, hk0]
    have e := P.uniq a hM j m (x + y) _ _ (hf m (x + y)) (P.add a hM j m x y _ _ (hf m x) (hf m y))
    rw [e]
    rfl
  let kx : (D.H a).N j → (Module.Dual K (HdR M.q j) →+ R.P) := fun x => AddMonoidHom.mk' (k0 x) (haddφ x)
  let k : (D.H a).N j →+ (Module.Dual K (HdR M.q j) →+ R.P) :=
    AddMonoidHom.mk' kx (fun x y => AddMonoidHom.ext fun φ => haddx x y φ)
  refine ⟨k, fun m x g hg φ => ?_⟩
  show (S.L m).toB (k0 x φ) = g φ
  rw [hk0, P.uniq a hM j m x _ _ (hf m x) hg]
end CrystallineSemistableComparison.Pb.Kap
