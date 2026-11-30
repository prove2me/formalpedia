-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.blockDiag_of_smith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:37:28.680605+00:00
-- url     : https://prove2.me/submissions/7009293a-aea3-4732-bf3c-7fa475ba389f

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_45.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TotalDegreeEplus
import Definitions.hex_e0.hex_fe.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ExponentFactorialAddSingleOne
import Definitions.hex_7a.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PartnersFactorsOfKernelSmith
import Theorems.hex_3c.hex_d1.Thm_Formalism_MainNotions_ColumnSystems_Pf_scale_to_O
import Theorems.hex_3f.hex_b9.Thm_Formalism_MainNotions_ColumnSystems_Pf_segForm_smul_right
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
open Classical
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {p : ℕ} {w : O} (hw : Irreducible w) (h2 : w ^ 2 = (p : O)) {r s : ℕ} (S : SegData s)
    (L : Submodule O (SegVs O r s S.t)) {n : ℕ} {al be : Fin n → SegVs O r s S.t} {β : Fin n → SegBlock s r}
    (hS : SmithData (segForm O p r S) L n al be β) {D : ℝ} (hD : 0 ≤ D) (g : ℕ)
    (hg : g ≤ (Finset.univ.filter fun i => vLE p (segForm O p r S (al i) (be i)) D).card) :
    BlockDiag p (segForm O p r S) L g D := by
  obtain ⟨hmem, hsupp, horth, -, -, -⟩ := hS
  set good := Finset.univ.filter fun i => vLE p (segForm O p r S (al i) (be i)) D with hgood
  let e : Fin g → Fin n := fun i => ((good.equivFin).symm (Fin.castLE hg i)).1
  have he : Function.Injective e := fun a b hab => by
    have h1 := Subtype.ext hab
    have h3 := (good.equivFin).symm.injective h1
    exact Fin.castLE_injective hg h3
  have hegood : ∀ i, vLE p (segForm O p r S (al (e i)) (be (e i))) D := fun i =>
    (Finset.mem_filter.1 ((good.equivFin).symm (Fin.castLE hg i)).2).2
  choose c z hz0 hzD hcz using fun i => scale_to_O hw h2 hD (hegood i)
  refine ⟨fun i => al (e i), fun i => c i • be (e i), fun i => β (e i), z,
    fun i => ⟨(hmem _).1, L.smul_mem _ (hmem _).2⟩, fun i b hb => ⟨(hsupp _ b hb).1, ?_⟩, fun i => ⟨hz0 i, hzD i⟩, ?_⟩
  · show c i • be (e i) b = 0
    rw [(hsupp _ b hb).2, smul_zero]
  · intro i l
    show segForm O p r S (al (e i)) (c l • be (e l)) = _
    rw [segForm_smul_right]
    by_cases hil : i = l
    · subst hil
      rw [if_pos rfl, hcz]
    · rw [if_neg hil, horth _ _ (fun h => hil (he h)), mul_zero]
end Formalism.MainNotions.ColumnSystems.Pf
