-- Prove2me | solution 1 for BookProof.ScalaronEsa.qgScalaronMode_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-10-03T10:50:20.471031+00:00
-- url     : https://prove2.me/submissions/a32ba924-95b0-4bba-9c23-5f9c7aa4b9f2

import Mathlib
import Definitions.hex_56.hex_08.Def_ChapterStrichartzWave
import Definitions.hex_c5.hex_4e.Def_ChapterStarobinskyPotential
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_5e.hex_87.Def_ChapterNavierStokesAffineFiberEsa
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_30.hex_53.Def_ChapterScalaronCoreEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_de.hex_41.Def_ChapterQuantumGravityDensitized

set_option autoImplicit false

open BookProof.FarisLavine in
theorem mulHamiltonian_symm_9aba (lam : ℕ → ℝ) :
    SymmetricOn (mulSymbolDomain lam) (mulHamiltonian lam) := by
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  congr 1
  funext n
  simp only [mulHamiltonian, mulSymbolOp, LinearMap.coe_mk, AddHom.coe_mk, mulSymbolFun,
    RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

open BookProof.FarisLavine BookProof.QuantumGravityDensitized BookProof.ScalaronEsa in
theorem solution (a b : ℕ → ℝ) (M alpha : ℝ) (Rc phi : ℕ → ℝ) :
    SymmetricOn (mulSymbolDomain (qgModeSymbol a b (qgScalaronModePotential M alpha Rc phi)))
      (qgScalaronModeHamiltonian a b M alpha Rc phi) := by
  exact mulHamiltonian_symm_9aba _
