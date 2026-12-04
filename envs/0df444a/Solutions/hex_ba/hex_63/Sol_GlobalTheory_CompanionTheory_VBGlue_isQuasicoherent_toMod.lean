-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.VBGlue.isQuasicoherent_toMod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:46:39.694039+00:00
-- url     : https://prove2.me/submissions/88289cb4-a8a2-4984-816e-6a5590667a21

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d0.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperFiniteness
import Definitions.hex_36.hex_b3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechSeparated
import Definitions.hex_db.hex_61.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_NaturalLeray
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d2.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSheafSecPresheaf
import Definitions.hex_42.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AffineCoverCohomologyFinite
import Theorems.hex_65.hex_8c.Thm_GlobalTheory_CompanionTheory_VBGlue_coord_ofCoord
import Theorems.hex_3f.hex_61.Thm_GlobalTheory_CompanionTheory_VBGlue_coord_res
import Theorems.hex_fd.hex_c1.Thm_GlobalTheory_CompanionTheory_VBGlue_sec_ext_coord
import Theorems.hex_a8.hex_fe.Thm_GroundTheory_Arith_SchemeCoh_H_smul_def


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.VBGlue
open GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} {κ : ι → Type} [∀ α, Fintype (κ α)]
  {g : ∀ α β, κ α → κ β → Γ(X, U α ⊓ U β)}
namespace GlobalTheory.CompanionTheory.VBGlue
theorem _root_.solution (hc : Coc g) (haff : ∀ α, IsAffineOpen (U α)) (hU : iSup U = ⊤) :
    (toMod g).IsQuasicoherent := by
  refine isQuasicoherent_of_affineCover (toMod g) U haff hU ?_ ?_
  · intro α f m
    have hD : X.basicOpen f ≤ U α := X.basicOpen_le f
    have := (haff α).isLocalization_basicOpen f
    obtain ⟨⟨b, e, rfl⟩, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers f)
      (coord g α hD (show secGroup g (X.basicOpen f) from m))
    choose a ha using hb
    refine ⟨e, (ofCoord hc α le_rfl a : secGroup g (U α)), ?_⟩
    change secRes g hD (ofCoord hc α le_rfl a) = (rs hD f ^ e) • (show secGroup g (X.basicOpen f) from m)
    refine sec_ext_coord hc α hD (funext fun k => ?_)
    rw [coord_res g hD α le_rfl hD, coord_ofCoord]
    have h1 := congrFun ((coordEquiv hc α hD).map_smul (rs hD f ^ e) (show secGroup g (X.basicOpen f) from m)) k
    refine Eq.trans ?_ h1.symm
    have h2 := ha k
    rw [Algebra.smul_def, map_pow] at h2
    exact h2
  · intro α f m hm
    have hD : X.basicOpen f ≤ U α := X.basicOpen_le f
    have := (haff α).isLocalization_basicOpen f
    have hz : ∀ k, ∃ e : ℕ, f ^ e * coord g α le_rfl (show secGroup g (U α) from m) k = 0 := fun k => by
      have h0 : algebraMap Γ(X, U α) Γ(X, X.basicOpen f) (coord g α le_rfl (show secGroup g (U α) from m) k) = 0 := by
        have h1 := coord_res g hD α le_rfl hD (show secGroup g (U α) from m) k
        have h2 : secRes g hD (show secGroup g (U α) from m) = 0 := hm
        rw [h2] at h1
        exact h1.symm.trans (congrFun (map_zero (coordEquiv hc α hD)) k)
      obtain ⟨⟨_, e, rfl⟩, he⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers f) _ _).1 h0
      exact ⟨e, he⟩
    choose e he using hz
    refine ⟨∑ k, e k, ?_⟩
    refine (show (f ^ (∑ k, e k)) • (show secGroup g (U α) from m) = 0 from ?_)
    refine sec_ext_coord hc α le_rfl (funext fun k => ?_)
    have h1 := congrFun ((coordEquiv hc α le_rfl).map_smul (f ^ (∑ k, e k)) (show secGroup g (U α) from m)) k
    refine h1.trans ?_
    have h3 := congrFun (map_zero (coordEquiv hc α le_rfl)) k
    refine Eq.trans ?_ h3.symm
    obtain ⟨c, hc'⟩ := Nat.exists_eq_add_of_le (Finset.single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
    change f ^ (∑ k, e k) * coord g α le_rfl (show secGroup g (U α) from m) k = 0
    rw [hc', pow_add, mul_comm (f ^ e k), mul_assoc, he k, mul_zero]
end GlobalTheory.CompanionTheory.VBGlue
