-- Prove2me | solution 1 for SYK.CLT.Setting.Z_sign_gauge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:10:44.51088+00:00
-- url     : https://prove2.me/submissions/3032b98d-b1b7-41fd-824e-74e6d4e17f28

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
public import Theorems.hex_6c.hex_e3.Thm_SYK_partitionFunction_sign_gauge


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT
namespace SYK.CLT
namespace Setting
theorem _root_.solution {q : ℕ} (S : Setting q) (β : ℝ) (n : ℕ)
    (g : CouplingSpace (S.N n) q) (s : Fin (S.N n) → ℝ)
    (hs : ∀ x, s x = 1 ∨ s x = -1) :
    S.Z β n (WithLp.toLp 2 fun I => signCharacter s I * g I) = S.Z β n g := by
  let P := S.params n
  let M := S.majorana n
  have hg := SYK.partitionFunction_sign_gauge P (S.N_even n) M β
    (fun I => couplingScale P * g I) s hs
  have hscale : (fun I => signCharacter s I * (couplingScale P * g I)) =
      (fun I => couplingScale P * (signCharacter s I * g I)) := by
    funext I
    ring
  have hg' : SYK.partitionFunction (β : ℂ)
        (hamiltonian P M (fun I => couplingScale P * g I)) =
      SYK.partitionFunction (β : ℂ)
        (hamiltonian P M (fun I => couplingScale P * (signCharacter s I * g I))) := by
    calc
      _ = SYK.partitionFunction (β : ℂ)
          (hamiltonian P M (fun I => signCharacter s I * (couplingScale P * g I))) := hg
      _ = _ := congrArg (fun J => SYK.partitionFunction (β : ℂ) (hamiltonian P M J)) hscale
  change SYK.partitionFunction (β : ℂ) (normalizedHamiltonian P M g) =
    SYK.partitionFunction (β : ℂ)
      (normalizedHamiltonian P M
        (WithLp.toLp 2 fun I => signCharacter s I * g I)) at hg'
  have hnormalized := congrArg
    (fun z : ℂ => (z / (Fintype.card (S.d n) : ℂ)).re) hg'.symm
  change (SYK.partitionFunction (β : ℂ)
      (normalizedHamiltonian P M (WithLp.toLp 2 fun I => signCharacter s I * g I)) /
      (Fintype.card (S.d n) : ℂ)).re =
    (SYK.partitionFunction (β : ℂ) (normalizedHamiltonian P M g) /
      (Fintype.card (S.d n) : ℂ)).re
  exact hnormalized
end Setting
end SYK.CLT
