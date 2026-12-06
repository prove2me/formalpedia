-- Prove2me | solution 1 for GlobalTheory.LvT.Pts.mem_pair_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T20:45:14.577923+00:00
-- url     : https://prove2.me/submissions/e6d60b8a-a254-4283-9ad0-b7247be213cc

import Mathlib
import Definitions.hex_c5.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemUnitOff
import Definitions.hex_bf.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValOUnramifiedDegreeOne
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_80.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMatrixBasisLatticeUpToDenominatorNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUnimodularLatticeLocalMatch
import Definitions.hex_97.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnimodularLatticeLocalConjSymm
import Definitions.hex_68.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvSmulMemOfRedL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Pts
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix GlobalTheory.Mem.Col2 GlobalTheory.LvT.Inh
open Formalism.HermitianLatticesTheory (localization₂ gmap IsUnimodular dual)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))} {T : ℕ}
namespace GlobalTheory.LvT.Pts
theorem _root_.solution {P : ST} (h : Unif T P.1) (hne : conjPrime₂ P.1 ≠ P.1) {d : Deco E n ST SG} (hd : d.Ok) (x : Sp E n) :
    x ∈ (pair h d hd).ker ↔ x ∈ localization₂ P.1.asIdeal (d.dnN P) := by
  rw [(hd.dnN_spec P hne).2.2.2]
  show x ∈ localization₂ P.1.asIdeal d.N ∧ d.f P x = 0 ↔ _
  constructor
  · rintro ⟨hx, h0⟩
    obtain ⟨s, hs, hx'⟩ := (memLoc _ _ _).1 hx
    exact (memLoc _ _ _).2 ⟨s, hs, (hd.mem_kerAt P _).2 ⟨hx', by rw [hd.f_smul P s x hx, h0, mul_zero]⟩⟩
  · intro hx
    obtain ⟨s, hs, hx'⟩ := (memLoc _ _ _).1 hx
    obtain ⟨h1, h2⟩ := (hd.mem_kerAt P _).1 hx'
    have hx : x ∈ localization₂ P.1.asIdeal d.N := (memLoc _ _ _).2 ⟨s, hs, h1⟩
    rw [hd.f_smul P s x hx] at h2
    exact ⟨hx, (mul_eq_zero.1 h2).resolve_left (mk_ne_zero hs)⟩
end GlobalTheory.LvT.Pts
