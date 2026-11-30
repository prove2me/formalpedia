-- Prove2me | solution 1 for GlobalTheory.MemN.GoodEx.Gen.cross
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T03:15:30.587769+00:00
-- url     : https://prove2.me/submissions/845ed888-a965-4c24-a970-98c1c793eba2

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_d9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_FrobeniusTorusMinpolyDegreeRootPowerSum
import Definitions.hex_c5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentralBinomLePowCardPrimesBetween
import Definitions.hex_78.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPrimeWindow
import Theorems.hex_18.hex_a9.Thm_GlobalTheory_MemN_GoodEx_exists_pow_eq
import Theorems.hex_9a.hex_f4.Thm_GlobalTheory_MemN_GoodEx_pow_deg
import Theorems.hex_52.hex_ce.Thm_GlobalTheory_MemN_GoodEx_finOrder
import Theorems.hex_c5.hex_1d.Thm_GlobalTheory_MemN_GoodEx_mem_roots_minpoly
import Theorems.hex_2e.hex_9f.Thm_GlobalTheory_MemN_GoodEx_Gen_root_ne
import Theorems.hex_c6.hex_a5.Thm_GlobalTheory_MemN_GoodEx_Gen_exc
import Theorems.hex_da.hex_ad.Thm_Reformulated_AutPerF_IsUnitBall_exists_pow_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Formalism.CyclotomicNorms
open GlobalTheory GlobalTheory.MemN GlobalTheory.MemN.GoodEx
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.MemN.GoodEx
namespace Gen
theorem _root_.solution {d e : ℕ} {T : Finset (ZMod g)ˣ} {x x' y z : Fbar g} (h : Gen d T x) (h' : Gen e T x') (he0 : 0 < e)
    (hed : e < d) {l : ℕ} (hl : l.Prime) (hn : ¬ Exc g d l) (hy : y ∈ rootsBar (minpoly (ZMod g) x))
    (hz : z ∈ rootsBar (minpoly (ZMod g) x')) : primeToPart l y ≠ primeToPart l z := by
  intro he
  obtain ⟨s, hs⟩ := exists_pow_eq hl (finOrder (h.root_ne hy)) (finOrder (h'.root_ne hz)) he
  refine hn (h.exc (s := s) hl hy he0 hed ?_)
  obtain ⟨j, -, rfl⟩ := mem_roots_minpoly hz
  have := pow_deg x'
  rw [h'.2.1] at this
  rw [hs, pow_right_comm, pow_right_comm x' (g ^ j), this]
end Gen
end GlobalTheory.MemN.GoodEx
