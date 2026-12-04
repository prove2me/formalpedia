-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.res_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:59:11.576208+00:00
-- url     : https://prove2.me/submissions/b05dca76-fcea-445c-b89c-c994574229f2

import Mathlib
import Definitions.hex_00.hex_a7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_IsDlogFirstChernClass
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_d1.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ResMIncl
import Theorems.hex_fd.hex_d9.Thm_CrystallineSemistableComparison_HT_resM_all
import Theorems.hex_6c.hex_e2.Thm_CrystallineSemistableComparison_HT_resM_incl
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_31.hex_4a.Thm_CrystallineSemistableComparison_B_P_zar
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil
import Theorems.hex_f3.hex_f6.Thm_CrystallineSemistableComparison_Pb_refl
import Theorems.hex_8f.hex_c0.Thm_CrystallineSemistableComparison_Pb_zar
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
variable {K : Type} [CommRing K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K))
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (s : ℕ) (𝒱 : Set X.Opens) (h𝒱 : sSup 𝒱 = ⊤) (r r' : ℤ) (hr : r' ≤ s) (n : ℕ) :
    Function.Bijective ((resM (TO q 1 s 𝒱) r r').pull n) := by
  let Q₀ : ObjectProperty (Thick (smFun X q)) :=
    St (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) ⊤ {⊤}
  have h0 : ∀ T, Q₀ T := fun T => ⟨trivial, ⊤, rfl, le_rfl⟩
  have h1 : TO q 1 s {⊤} ≤ Q₀ := fun T _ => h0 T
  have h2 : TO q 1 s 𝒱 ≤ TO q 1 s {⊤} := fun T hT => ⟨hT.1, ⊤, rfl, le_rfl⟩
  have b0 := resM_all Q₀ h0 r r' n
  have b1 := refl (γ := dividedPowersBot K) (q := q) (κ := Ideal.Quotient.mk ⊥) ⊤ 1 s (Or.inl ⟨rfl, rfl⟩) {⊤} h1 r r' hr n
  have b2 := (zar (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) (TF 1 s) (Or.inl ⟨rfl, 1, s, rfl⟩) 𝒱 {⊤} h2
    (fun W _ => by rw [h𝒱]; exact le_top) n).1 r r'
  have e : ⇑((resM (TO q 1 s 𝒱) r r').pull n) = ((incl h2).sq (incl_fil h2 r) (incl_fil h2 r')).pull n ∘
      ((incl h1).sq (incl_fil h1 r) (incl_fil h1 r')).pull n ∘ (resM Q₀ r r').pull n := funext fun x =>
    (resM_incl h2 r r' n x).trans (congrArg _ (resM_incl h1 r r' n x))
  rw [e]
  exact b2.comp (b1.comp b0)
end CrystallineSemistableComparison.HT
