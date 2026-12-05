-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.QredFlat.flat_cone
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:01:40.447802+00:00
-- url     : https://prove2.me/submissions/67f9b209-48a3-402c-8225-fe87c01d6a31

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_c0.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientReductionBijectiveOfFlat
import Theorems.hex_0f.hex_2b.Thm_GlobalTheory_CompanionTheory_QredFlat_flat_sh
import Theorems.hex_46.hex_ce.Thm_GlobalTheory_CompanionTheory_QredFlat_mem_lp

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
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Ls CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.LsG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.QredFlat
variable {W : Type} [CommRing W]
theorem solution {K L : Cx.{1} W} (f : Cx.Hom K L (RingHom.id W)) {l m : ℕ} (hK : FlatL l m K)
    (hL : FlatL l m L) : FlatL l m (cone f) := by
  intro i
  refine ⟨fun x => Prod.ext ((hK i).1 x.1) ((flat_sh hL i).1 x.2), fun a b h x hx => ?_⟩
  have h1 : ((l : W) ^ b) • x.1 = 0 := congrArg Prod.fst hx
  have h2 : ((l : W) ^ b) • x.2 = 0 := congrArg Prod.snd hx
  obtain ⟨s, hs⟩ := mem_lp.1 ((hK i).2 a b h _ h1)
  obtain ⟨t, ht⟩ := (flat_sh hL i).2 a b h _ h2
  exact mem_lp.2 ⟨(s, t), Prod.ext hs ht⟩
