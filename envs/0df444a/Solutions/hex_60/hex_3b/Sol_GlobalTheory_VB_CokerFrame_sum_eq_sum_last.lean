-- Prove2me | solution 1 for GlobalTheory.VB.CokerFrame.sum_eq_sum_last
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:42:10.470715+00:00
-- url     : https://prove2.me/submissions/f361d1b3-30d5-4a59-83c3-f252ab36ca3b

import Mathlib
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_c2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientBundleFrameExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM resM_resM resM_smul app_resM sec_ext_of_cover)
open GlobalTheory.LB (exists_fun_of_cover)
open GlobalTheory GlobalTheory.VB GlobalTheory.VB.CokerFrame
variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens} {ι : Type} [Fintype ι]
theorem solution {M : Type*} [AddCommMonoid M] {N l : ℕ} (hl : l ≤ N) (g : Fin N → M)
    (hg : ∀ j : Fin N, (j : ℕ) < l → g j = 0) :
    ∑ j, g j = ∑ k : Fin (N - l), g ⟨l + k, by omega⟩ := by
  symm
  refine Finset.sum_of_injOn (fun k : Fin (N - l) => (⟨l + k, by omega⟩ : Fin N))
    (fun a _ b _ hab => ?_) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) (fun j _ hj => ?_)
    (fun _ _ => rfl)
  · have := congrArg Fin.val hab
    simp only at this
    exact Fin.ext (by omega)
  · refine hg j (Nat.lt_of_not_le fun hlj => hj ⟨⟨j - l, by omega⟩, by simp, Fin.ext ?_⟩)
    simp only
    omega
