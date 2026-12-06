-- Prove2me | solution 1 for CrystallineSemistableComparison.Pb.Kap.CgEmpty.thick_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:36:10.359633+00:00
-- url     : https://prove2.me/submissions/27b391b9-fe2a-4193-b6a7-28e7f6cfcd81

import Definitions.hex_58.hex_48.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ChainOf
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_5e.hex_1b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_ValuationChainProofs_CgBasis
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry Limits GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Kap
open CrystallineSemistableComparison.Pb.Kap.CgEmpty
variable {O' : Type} [CommRing O'] {R' : Type} [CommRing R'] {I' : Ideal R'}
namespace CrystallineSemistableComparison.Pb.Kap.CgEmpty
theorem _root_.solution {γ : DividedPowers I'} {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of O')} {κ : O' →+* R' ⧸ I'}
    (hX : IsEmpty X) (T : Thick (nlFun γ 0 X q κ)) : Subsingleton T.B := by
  have h1 : Subsingleton (T.B ⧸ T.J) := by
    by_contra hn
    rw [not_subsingleton_iff_nontrivial] at hn
    obtain ⟨M, hM⟩ := Ideal.exists_maximal (T.B ⧸ T.J)
    exact hX.elim ((pt T).base ⟨M, hM.isPrime⟩)
  have hJ : T.J = ⊤ := Ideal.Quotient.subsingleton_iff.1 h1
  obtain ⟨n, hn⟩ := T.adm.2 rfl
  rw [hJ, Ideal.top_pow] at hn
  have h2 : (1 : T.B) ∈ (⊤ : Ideal T.B) := Submodule.mem_top
  rw [hn] at h2
  exact subsingleton_of_zero_eq_one ((Submodule.mem_bot _).1 h2).symm
end CrystallineSemistableComparison.Pb.Kap.CgEmpty
