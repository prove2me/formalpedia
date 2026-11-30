-- Prove2me | solution 1 for GlobalTheory.SelfConjMem.lt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:31:22.985778+00:00
-- url     : https://prove2.me/submissions/de5bf1c8-9211-462b-ad12-de36efbd9fd7

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_96.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapParts
import Definitions.hex_1e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ProdDetMemHaO
import Definitions.hex_22.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BlockProdMemAtSelfConjPlaces
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.SelfConjMem
variable {C : Type} [Field C] {Ty : Type} {r : Ty → ℕ} {Orb : Type} [Fintype Orb] (tau : Orb → ZMod 2 → Ty)
  {N n : ℕ} (pl : Fin N × Fin 2 ↪ Fin n)
omit [Fintype Orb]
namespace GlobalTheory.SelfConjMem
theorem _root_.solution (hinj : Function.Injective fun x : Orb × ZMod 2 => tau x.1 x.2) {ρ ρ' : Fin N} {w w' : Var r tau}
    {col col' : Fin 2} (h : lt tau pl ρ w col = lt tau pl ρ' w' col') :
    ρ = ρ' ∧ col = col' ∧ w' = ⟨w.1, w'.2.1, w.2.2⟩ := by
  obtain ⟨o, g, s, i⟩ := w
  obtain ⟨o', g', s', i'⟩ := w'
  have h1 : tau o s = tau o' s' := congrArg Sigma.fst h
  have h2 : ((o, s) : Orb × ZMod 2) = (o', s') := hinj h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  have h3 := eq_of_heq (Sigma.mk.inj h).2
  obtain ⟨rfl, h4⟩ := Prod.mk.inj h3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pl.injective h4)
  exact ⟨rfl, rfl, rfl⟩
end GlobalTheory.SelfConjMem
