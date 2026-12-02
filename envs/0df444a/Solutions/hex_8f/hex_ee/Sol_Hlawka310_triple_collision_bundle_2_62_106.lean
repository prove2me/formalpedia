-- Prove2me | solution 1 for Hlawka310.triple_collision_bundle_2_62_106
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-12-01T15:38:23.666564+00:00
-- url     : https://prove2.me/submissions/058df986-9b14-40c8-b805-3583b4dc40d8

import Theorems.hex_49.hex_60.Thm_Hlawka310_clippedReplaySoundness


private theorem HlawkaSchatten.MiddlePrimal.ClippedChartTree.sound : ∀ {n ns nc nb : Nat} {M : HlawkaSchatten.MiddlePrimal.ClippedChartReplay n ns nc nb} {p : Real} {a b q : Rat}
  {grid : HlawkaSchatten.Threshold.PowerGrid n} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3},
  @HlawkaSchatten.MiddlePrimal.ClippedReplayFacts n ns nc nb M p a b q grid X →
    ∀ {R : HlawkaSchatten.MiddlePrimal.RatioRanges},
      R.Contains X
          (@HlawkaSchatten.MiddlePrimal.ChartReplay.orders n ns
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@HlawkaSchatten.MiddlePrimal.ClippedChartReplay.core n ns nc nb M))
          (@HlawkaSchatten.MiddlePrimal.ChartReplay.signs n ns
            (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))
            (@HlawkaSchatten.MiddlePrimal.ClippedChartReplay.core n ns nc nb M)) →
        ∀ (tree : HlawkaSchatten.MiddlePrimal.ClippedChartTree ns nc nb),
          @Eq.{1} Bool (@HlawkaSchatten.MiddlePrimal.ClippedChartTree.check n ns nc nb M R tree) Bool.true → False :=
  Hlawka310ClippedReplay.Facts.clippedTreeSound Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.RatioRanges.start_contains : ∀ {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {p : Real} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s →
    (HlawkaSchatten.MiddlePrimal.tailRatioRanges
          (@OfNat.ofNat.{0} Rat (nat_lit 1) (@Rat.instOfNat (nat_lit 1)))).Contains
      X o s :=
  Hlawka310ClippedReplay.Facts.startContains Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.chartFacts_of_triangle_powers : ∀ {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {a p : Real} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) a →
    @LE.le.{0} Real Real.instLE a p →
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
          (@Rat.cast.{0} Real Real.instRatCast θ.k) →
        @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
            (@Rat.cast.{0} Real Real.instRatCast θ.d) →
          @LT.lt.{0} Real Real.instLT (@Rat.cast.{0} Real Real.instRatCast θ.A)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))))) →
            @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                  (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                  (@Rat.cast.{0} Real Real.instRatCast θ.firstTail)) →
              @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                  (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                    (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                      (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                      (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                    (@Rat.cast.{0} Real Real.instRatCast θ.secondTail)) →
                @LE.le.{0} Real Real.instLE
                    (@OfNat.ofNat.{0} Real (nat_lit 2)
                      (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast
                        (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))
                          (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))
                    (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                      (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                        (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                        (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                      a) →
                  @LE.le.{0} Real Real.instLE
                      (@OfNat.ofNat.{0} Real (nat_lit 3)
                        (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                          (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
                      (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
                        (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                          (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd)
                            (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
                            (@Rat.cast.{0} Real Real.instRatCast θ.firstTail))
                          (@Rat.cast.{0} Real Real.instRatCast θ.secondTail))
                        a) →
                    HlawkaSchatten.DiagonalCutoff4.OrderedChart p (@Rat.cast.{0} Real Real.instRatCast θ.k)
                        (@Rat.cast.{0} Real Real.instRatCast θ.A) (@Rat.cast.{0} Real Real.instRatCast θ.d) X o s →
                      HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s :=
  Hlawka310ClippedReplay.Facts.chartTrianglePowers Hlawka310.clippedReplaySoundness

@[simp] private theorem HlawkaSchatten.MiddlePrimal.dot_zero : ∀ (z : Fin (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16))) → Real),
  @Eq.{1} Real
    (HlawkaSchatten.MiddlePrimal.dotForm
      (@OfNat.ofNat.{0} HlawkaSchatten.MiddlePrimal.FrameForm (nat_lit 0)
        (@Zero.toOfNat0.{0} HlawkaSchatten.MiddlePrimal.FrameForm
          (@Pi.instZero.{0, 0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))) (fun a => Rat)
            fun i => @MulZeroClass.toZero.{0} Rat (@instMulZeroClassOfSemiring.{0} Rat Rat.semiring))))
      z)
    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) :=
  Hlawka310ClippedReplay.Facts.dotZero Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.MiddlePrimal.ordered_chart_small_row_bank : ∀ {p K : Real} {θ : HlawkaSchatten.MiddlePrimal.ChartParameters} {X : HlawkaSchatten.DiagonalCutoff4.Matrix3}
  {o :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
        Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))}
  {s :
    Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) →
      Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) → Bool},
  HlawkaSchatten.MiddlePrimal.ChartFacts θ p X o s →
    @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))
        (@Rat.cast.{0} Real Real.instRatCast θ.k) →
      @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
          (@Rat.cast.{0} Real Real.instRatCast θ.d) →
        @LE.le.{0} Real Real.instLE (@Rat.cast.{0} Real Real.instRatCast θ.A)
            (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul)
              (@OfNat.ofNat.{0} Real (nat_lit 3)
                (@instOfNatAtLeastTwo.{0} Real (nat_lit 3) Real.instNatCast
                  (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))
                    (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))))
              (@HDiv.hDiv.{0, 0, 0} Real Real Real
                (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid))
                (@OfNat.ofNat.{0} Real (nat_lit 401523)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 401523) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 401522) (instOfNatNat (nat_lit 401522)))
                      (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 401521) (instOfNatNat (nat_lit 401521)))))))
                (@OfNat.ofNat.{0} Real (nat_lit 500000)
                  (@instOfNatAtLeastTwo.{0} Real (nat_lit 500000) Real.instNatCast
                    (@Nat.instAtLeastTwoHAddOfNat
                      (@OfNat.ofNat.{0} Nat (nat_lit 499999) (instOfNatNat (nat_lit 499999)))
                      (@Nat.instNeZeroSucc
                        (@OfNat.ofNat.{0} Nat (nat_lit 499998) (instOfNatNat (nat_lit 499998))))))))) →
          @LT.lt.{0} Real Real.instLT (HlawkaSchatten.DiagonalConstruction.tripleDeficit p K X)
              (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) →
            HlawkaSchatten.MiddlePrimal.SmallRowCutAt p K →
              And
                (∀ (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
                  @LT.lt.{0} Real Real.instLT
                    (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero))
                    (HlawkaSchatten.DiagonalCutoff4.signedPair X s i
                      (o i
                        (@OfNat.ofNat.{0} (Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))
                          (nat_lit 0)
                          (@Fin.instOfNat (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))
                            (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 2) (instOfNatNat (nat_lit 2))))
                            (nat_lit 0))))))
                (∀ (i : Fin (@OfNat.ofNat.{0} Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))),
                  @LE.le.{0} Real Real.instLE
                    (@HlawkaSchatten.LinearCertificate.Row.eval
                      (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                      (HlawkaSchatten.MiddlePrimal.smallRow310Rule i) (HlawkaSchatten.MiddlePrimal.chartPoint p X))
                    (@Rat.cast.{0} Real Real.instRatCast
                      (@HlawkaSchatten.LinearCertificate.Row.bound
                        (@OfNat.ofNat.{0} Nat (nat_lit 16) (instOfNatNat (nat_lit 16)))
                        (HlawkaSchatten.MiddlePrimal.smallRow310Rule i)))) :=
  Hlawka310ClippedReplay.Facts.orderedSmallRows Hlawka310.clippedReplaySoundness

private theorem HlawkaSchatten.Threshold.rational_rpow_lower : ∀ {x y p : Rat} (a b : HlawkaSchatten.Threshold.LogWitness),
  a.Valid x →
    b.Valid y →
      @LE.le.{0} Rat Rat.instLE (@OfNat.ofNat.{0} Rat (nat_lit 0) (@Rat.instOfNat (nat_lit 0))) p →
        @LE.le.{0} Rat Rat.instLE (@Int.cast.{0} Rat Rat.instIntCast (@Prod.snd.{0, 0} Int Int b.bounds))
            (@HMul.hMul.{0, 0, 0} Rat Rat Rat (@instHMul.{0} Rat Rat.instMul) p
              (@Int.cast.{0} Rat Rat.instIntCast (@Prod.fst.{0, 0} Int Int a.bounds))) →
          @LE.le.{0} Real Real.instLE (@Rat.cast.{0} Real Real.instRatCast y)
            (@HPow.hPow.{0, 0, 0} Real Real Real (@instHPow.{0, 0} Real Real Real.instPow)
              (@Rat.cast.{0} Real Real.instRatCast x) (@Rat.cast.{0} Real Real.instRatCast p)) :=
  Hlawka310ClippedReplay.Facts.rationalPowerLower Hlawka310.clippedReplaySoundness




namespace HlawkaSchatten.MiddlePrimal

private theorem asRow_eval (c : FrameForm) (d : ℚ) (z : Fin 16 → ℝ) :
    (asRow c d).eval z=dotForm c z := rfl

private theorem asRow_bound (c : FrameForm) (d : ℚ) : (asRow c d).bound=d := rfl

end HlawkaSchatten.MiddlePrimal



open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def gridExponents310SharedP16D5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10228077524619, 10228077524622), (10457755635690, 10457755635693), (10689021058540, 10689021058543),
  (10921860825779, 10921860825782), (11156262265751, 11156262265754), (11392212991589, 11392212991592), (11629700890822, 11629700890825),
  (11868714115506, 11868714115509), (12109241072839, 12109241072842), (12351270416238, 12351270416241), (12594791036839, 12594791036842),
  (12839792055409, 12839792055412), (13086262814623, 13086262814626), (13334192871714, 13334192871717), (13583571991441, 13583571991444),
  (13834390139391, 13834390139394), (14086637475563, 14086637475566), (14340304348246, 14340304348249), (14595381288154, 14595381288157),
  (14851859002814, 14851859002817), (15109728371198, 15109728371201), (15368980438570, 15368980438573), (15629606411553, 15629606411556),
  (15891597653394, 15891597653397), (16154945679421, 16154945679424), (16419642152683, 16419642152686), (16685678879760, 16685678879763),
  (16953047806741, 16953047806744), (17221741015346, 17221741015349), (17491750719216, 17491750719219), (17763069260320, 17763069260323),
  (18035689105518, 18035689105521), (18309602843233, 18309602843236), (18584803180260, 18584803180263), (18861282938680, 18861282938683),
  (19139035052890, 19139035052893), (19418052566736, 19418052566739), (19698328630751, 19698328630754), (19979856499485, 19979856499488),
  (20262629528926, 20262629528929), (20546641174017, 20546641174020), (20831884986248, 20831884986251), (21118354611330, 21118354611333),
  (21406043786957, 21406043786960), (21694946340623, 21694946340626), (21985056187530, 21985056187533), (22276367328547, 22276367328550),
  (22568873848244, 22568873848247), (22862569912987, 22862569912990), (23157449769089, 23157449769092), (23453507741022, 23453507741025),
  (23750738229687, 23750738229690), (24049135710727, 24049135710730), (24348694732903, 24348694732906), (24649409916512, 24649409916515),
  (24951275951852, 24951275951855), (25254287597738, 25254287597741), (25558439680053, 25558439680056), (25863727090351, 25863727090354),
  (26170144784491, 26170144784494), (26477687781319, 26477687781322), (26786351161377, 26786351161380), (27096130065660, 27096130065663),
  (27407019694401, 27407019694404)
]

private def supportGrid310SharedP16D5N64 : PowerGrid 64 := ⟨fun i => gridExponents310SharedP16D5N64[i.val]!⟩

private theorem supportGridValid310SharedP16D5N64 : supportGrid310SharedP16D5N64.Valid (16/11:ℚ) (16/11:ℚ) := by
  decide +kernel


end HlawkaSchatten.MiddlePrimal


open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

private theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _


private theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]


@[simp] private theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]


private theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)


private theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i


end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalCutoff6

private theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]

private theorem pair0 (X : Fin 3 → Fin 3 → ℝ) : pair X 0 = X 1+X 2 := by
  rw [pair,total_eq];abel

private theorem pair1 (X : Fin 3 → Fin 3 → ℝ) : pair X 1 = X 0+X 2 := by
  rw [pair,total_eq];abel

private theorem pair2 (X : Fin 3 → Fin 3 → ℝ) : pair X 2 = X 0+X 1 := by
  rw [pair,total_eq];abel



end HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

private theorem pair_eq_of_distinct (X : Fin 3 → Fin 3 → ℝ) (i j l : Fin 3)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) : pair X i = X j+X l := by
  fin_cases i <;> fin_cases j <;> fin_cases l <;> try contradiction
  all_goals first
    | exact pair0 X
    | exact (pair0 X).trans (add_comm _ _)
    | exact pair1 X
    | exact (pair1 X).trans (add_comm _ _)
    | exact pair2 X
    | exact (pair2 X).trans (add_comm _ _)


private theorem raw_linear_data {p k A : ℝ} (hp : 1 ≤ p) (X : Fin 3 → Fin 3 → ℝ)
    (h : RawFrame p k A X) :
    RawLinearData k A X (fun j => lpNorm p (X j))
      (fun i => lpNorm p (pair X i)) (lpNorm p (total X)) := by
  have hn (j : Fin 3) := lpNorm_nonneg p (X j)
  have hs : lpNorm p (X 0)+lpNorm p (X 1)+lpNorm p (X 2)=3 := by
    simpa [Fin.sum_univ_three] using h.sum
  constructor
  · exact hs
  · exact hn
  · exact h.row_total
  · exact h.total_one
  · exact h.total_cap
  · intro j i;exact abs_le.mp (norm_apply_le_lpNorm hp (X j) i)
  · intro i;simpa [total_eq] using abs_le.mp (norm_apply_le_lpNorm hp (total X) i)
  · intro i;exact lpNorm_nonneg p (pair X i)
  · intro i;fin_cases i
    · change lpNorm p (pair X 0) ≤ 3-lpNorm p (X 0)
      rw [pair0];linarith only [lpNorm_add hp (X 1) (X 2),hs]
    · change lpNorm p (pair X 1) ≤ 3-lpNorm p (X 1)
      rw [pair1];linarith only [lpNorm_add hp (X 0) (X 2),hs]
    · change lpNorm p (pair X 2) ≤ 3-lpNorm p (X 2)
      rw [pair2];linarith only [lpNorm_add hp (X 0) (X 1),hs]
  · intro i
    have hh := lpNorm_add hp (total X) (-X i)
    simpa [pair,sub_eq_add_neg] using hh
  · intro i
    have hh := lpNorm_add hp (pair X i) (X i)
    simpa [pair] using hh
  · intro i j l hij hil hjl
    rw [pair_eq_of_distinct X i j l hij hil hjl]
    have hh := lpNorm_add hp (X j+X l) (-X l)
    have he : X j+X l+-X l = X j := by abel
    rw [he,lpNorm_neg] at hh
    linarith
  · simpa [Fin.sum_univ_three] using h.linear_failure


private theorem raw_pair_positive {p k A : ℝ} (hp : 1 ≤ p) (hk : 1 < k) (hA : A < 3)
    (X : Matrix3) (h : RawFrame p k A X) (i : Fin 3) : 0 < lpNorm p (pair X i) := by
  let N (j : Fin 3) := lpNorm p (X j)
  let P (j : Fin 3) := lpNorm p (pair X j)
  let T := lpNorm p (total X)
  have hd : RawLinearData k A X N P T := raw_linear_data hp X h
  change 0 < P i
  by_contra! hz
  have hi : P i = 0 := le_antisymm hz (hd.Pnonneg i)
  have ht : T = N i := by linarith only [hd.Tpair i,hd.Ntotal i,hi]
  have hn : N i < 3 := lt_of_le_of_lt ((hd.Ntotal i).trans hd.Tcap) hA
  have htotal : P 0 + P 1 + P 2 ≤ 3+N i := by
    fin_cases i
    · change P 0 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 0
      linarith only [hd.sum,hi,hd.Ptriangle 1,hd.Ptriangle 2]
    · change P 1 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 1
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 2]
    · change P 2 = 0 at hi
      change P 0 + P 1 + P 2 ≤ 3+N 2
      linarith only [hd.sum,hi,hd.Ptriangle 0,hd.Ptriangle 1]
  have hcross := mul_le_mul_of_nonneg_left htotal (show 0 ≤ k by linarith only [hk])
  have hpos := mul_pos (sub_pos.mpr hk) (sub_pos.mpr hn)
  nlinarith only [hd.failure,ht,hcross,hpos]


end HlawkaSchatten.DiagonalCutoff4




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked2

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[615446602614770748221751244267593137076982493052124238645327426380638414749751080750724613286092217484933889968247444232331506699036241929414773984272464709550212739667807449416718062919506710846081323751576492421974481003409475091329977174993818431397333383596682730639196049264948069269564631696326790634751159314670446258190540528925278491351510656798304590203751691498055427561059422511848983796918931124915723,
  1058254716417992004524447165047262902234861686654754686008492502386790061579871279697868446040412502435123924691904798123580852851420540361828970567356110012797978556652929950843539491376769367368794593616036605431025035424121102369507777562180796026448241391868690031728762302536308936795398843700221361534089316452633617533624483612435864214534079043027543093520477186947707434846741471006879512136921805617014183,
  613862489535618069639755631666326072541510345881144160040042877048705894020059258896279240610312198995655108528689337563118574910645624918315850906834677392465851177191817861881346213880207022518905073112631680084544049262339117492675167889568265846656921649780712409250330071582122921931131116411865308897176623854018260342643219472596157554113368975591120390964050485265725261509611152037754490691221872698468397,
  809542389759886871428143840161387850125190774826292801023912731723216894361144112654724989581310186225544365162757015359663809841092698294090045019918501727019179768557029489222676133231576371001906308968853188962583846598503976921372528330371599591819374039452853439782209876935858604370402189157304806932378249983872839284668222056061387485135810330430895005713172618092649388023887873708568422058954813293481579,
  874586634162635250960415978452463485244217070118065886955187450073009635994375157131170311016829784444200199853416587770287159847677131818921712964218917414130365489331728395618940177016661461853602526042625735199157631669508479006173583395924310082947244051204428971631234672116935934742952837187941874857015279900786923482596182821362970130038700380654253500515582907457212830016455156092382397327705200894429369,
  705448483488211809386632018959882725802198181819650144350424647415858831932342970114918805921263516387025678311316125803376156942811127534759375417103035515982641719672513490975855421481994247533583213247256614373724233379212540721109660857940962700917644400451978441011238126122317964724426106640720756367566611618137836722419460486825892547970158519697424805792861670239664805775698504192576824480517847396762716,
  792232081856922404311616652178939426956289143123374908693160250403703206190359032953086719108334821959414592447429912908858897250450974875582211149616350452160683917023685240072245139203894534526335961021666259857646381350349375117802424122132751748130381387650037648041299652432386605761514102035688322125678914907119741568607396411567121329268822508914912601547551984822742149031142720343392045966672186336597368,
  747952346375451681017450583461927627904339256961767226029254989254288233128607025019441694497540755660633874242077123683386435612187945626546492250565133628898021252218686772005131643432892432108998313884260007872211043705267771163499486575535222961221412398076719155969456194833226784959397798025408077816360185680197848156582705546870405942264657222148604710103585061822399501250813137506216963267230455771444455,
  624142065066169340440192527040136552347750095481743373653988581255997736192920993448242756716952115406727640592032146556877203028659126302297488268302696055868705587389105648699295769618926843959862649745540149458263702181931195143891092757807234656903086227815600715259257489540704486058045948051605307118984165444739034053997887246383516865885750230459231252355119979680587144941402353983453036769000514767537145,
  641139267336907265573268428244002714402274194431286761849607888736718274563266922121740751736655007546015788470774888288580416662249693282304884292747183928397136886281638897490704002822193886660605619558543293455191644642849519847559619949918307296646609889331187664981412939354672109581093840754148924125790685316040547207121061861587275719255007524704017689119232445712914687467589469453310732838492327369235812,
  622441399185871599875975154472466903624959481645607006873873241619668640214089310984104973603747646166783952814099823071024605531110302784680177183507197828469025385128164790605380975408599189978651190548058856489144191507273231135297956998922160509940473745115127154981762118887669984808166514501084500623928492861186225367671246139620652543687323286675230174761069735330920294958573612658318470891956344799258883,
  832706758076640004274500629081228744334996186103259563927544870403615359884809081407550382453628781472027612881561980727913055083563797824672760503365088422930034995906471199968105873645702202200710931780126734999737339785272357983696315599636385561142589308797388350927798593728639728532903834789276678615829797655133258760782167205720250127995644653089233658616935358720685541868486618402650742059216148941094661,
  271639598006125640685127193809738396932058100931003972075242712877097024026374086330150286981358048445554490092455750773045684604381120080548377443019547414288026267869568180210941671510755925316583835021578302572710566018747201119065189999147277822757608005644739104309412117429643131]

private def model : ClippedChartReplay 64 203 21 0 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![true,true,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(7245207/100000000:ℚ),(7245207/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1643773103059/2000000000000:ℚ),(42867897/100000000:ℚ),(6749121/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(7245207/100000000:ℚ),(3132069/12500000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(1747117/100000000:ℚ),(7245207/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3569223633823/5000000000000:ℚ),(15245853/50000000:ℚ),(40733677/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581998592839/1000000000000:ℚ),(50975649/100000000:ℚ),(36376989/100000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9725095481369/10000000000000:ℚ),(6371649/50000000:ℚ),(346261/20000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3569223633823/5000000000000:ℚ),(40733677/100000000:ℚ),(15245853/50000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4727628282579/5000000000000:ℚ),(78963/625000:ℚ),(78963/625000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(581998592839/1000000000000:ℚ),(36376989/100000000:ℚ),(50975649/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(6301761778503/10000000000000:ℚ),(835671/3125000:ℚ),(50975649/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1748602933059/2000000000000:ℚ),(16192457/50000000:ℚ),(6749121/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(717056720339/1000000000000:ℚ),(333443/625000:ℚ),(5802517/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(5228670113533/10000000000000:ℚ),(9202501/20000000:ℚ),(9202501/20000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4862547735447/5000000000000:ℚ),(6371649/50000000:ℚ),(7182693/100000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6301761778503/10000000000000:ℚ),(50975649/100000000:ℚ),(835671/3125000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2000000003059/2000000000000:ℚ),(3132069/12500000:ℚ),(7245207/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1643773103059/2000000000000:ℚ),(6749121/100000000:ℚ),(42867897/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3313174358823/5000000000000:ℚ),(40733677/100000000:ℚ),(40733677/100000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4109432758823/5000000000000:ℚ),(42867897/100000000:ℚ),(23741399/100000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4109432758823/5000000000000:ℚ),(23741399/100000000:ℚ),(42867897/100000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![]

private def tree : ClippedChartTree 203 21 0 :=
  .split 0 true
  (.split 1 true
  (.split 0 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 12 2806336466033552582849502073242766366540368546747802773256491521012863690129506644549019700330061951767202951121220000872143816008501174935738219552828865084709447094730956425737961728 (-459262216940329643049/125000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 551974849371295106936507391087528752889413368745395573146103601164388465378534478302862451816673127586340121278241602526436744026834960116982868764355804160340969202919920233474242585164047740043467577260342718717990173213480219279168290166833408 (-371978574325122513/100000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1396879635381717327577949584038010087075713160645086717191986293365768078007291407056618171123565869131576138412204611899658120270704499547482456746087792491164903785659976040798121994445831170702880571164048025677208554825439002676356621656817920 (-470452172833351878009/125000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 983038253702492392705172952853645435032687383550994760630022794189950925290924219858840153255795362060993337836537143976511261670784645567119658349783461192940599993694515401456715226591881938728275661922361163875373828094270139405929078888628353 (-7284364867683121497/1953125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1949650608492014706126741905763800398265920484619678962883250981789471722447797232990720298171113087811592956483290376650195480097096010945877115634535538091121278967984947063309748868758778544012910930464744665735876618946467746941863236987134081 (-37645644409923179823/10000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1724142684162626805035049210144716458387051898551968960764711980878276994142211372258671889984639051766855594848896350091302853581854258749909612808360723612008677265552375164088961622627866971243581498418929184513011878207847012075592323684188291 (-116396807405895249999/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 282072222637323022811609535461691441298387093932121040929091002803902520555779396644902256728213371432596231822004916276081700827813165479819518239668950374589068204185909951938497412678928604667517062563544859806935735172308860357756427798741256 (-1877251786408973899743/500000000000000000000:ℚ) true)))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1040798339864499794406135806514773516907236062110085052245684305506205122776557227316954733329356155110809505670323908518929776652041786821508061532434607118924309455093168208613216313613931082524211307518130167340794860048274178896785767615926403 (-375136091711036685063/100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 653510658660610905406879203267711495817618723112287039484037907179707514362517934924853770595400043813206283978406525598037757094311763584068655180921880909461149214538167100600390290339779740263786453974992577240316547901832285534313466411516168 (-114929906926095909/31250000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 316014395667466238332672664182273557795711231767675969581180783328204053396146288935473114223927758812878580873494239772521012602891237765745978711710643535188418412837538703405447995227389619549617026078161821550423985867771444565026291257868552 (-1821732361209011617239/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 908397255501845006632251817223636990468147631005542414138092630870745023379905163767407999846308717630428538910744050673053580477537852384006226499093397103805073827897983326442199410994906052116767558308975647895640547507109743917413175894503688 (-941320982240590162899/250000000000000000000:ℚ) true))))))))))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 586285586480443217465116254776299508635457433650399661046310345912490024259771679130234442141769107585481275105667044245458141955900131964842750363927526578477695518976908219134827817327759893056339400923588206768791172948484640168522482104250497 (-93029238517441651611/25000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1316208303722197178542725516386904526469429056810656425647787948821149432742188879877874614477220973569770801155452674602717592316812147593381320751269700105997585201606148264205121019522704921398281602652985927289627989447960653931078608405766274 (-187931712518790825597/50000000000000000000:ℚ) true))
  (.split 1 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1190875861643955103178918766952855104059530112988111222680256353312557872553236944294768757376387097040799721877148116657665812733961670027542877591231139114814108248332832012563930284088491816955946368379858025903943180125434494659528094377857153 (-186499289148523748637/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1949785088798721576030106724486648926831760632083228572126734532284682716685344724446705168503058282690358806460978952406884380937900811732177177517074080764525941933774298685123462223322306989664135453862907193194462319317233789159768101322928258 (-941095999602918710589/250000000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 611959030909844886300011484768814653076265622834123323331522780481498589952432660212534580659435138221261315614963080943133847274940930097526326448695850304571638587152997834245529533713298426493292584355146114876664568616450779977842670639554689 (-233599347169406601/62500000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 951337627492914373932639514539808885650644321014250313363216175097231919963180709440920498906611630334766589808534597187108822109656834287368112729116362321515016992888055470290258387252070371169200491115817824327540185983929805388391129670111362 (-1875792227299674277767/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 311466471214134045272571689296371293101106585549065032888306146910961861025066136657819804077923973844866040668423970329888166435353940008822197093315956656250982231153482358416356453367313604322058676955149495947932731407967233620495262254190721 (-1874412156142995277707/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 224693750066941558918764827081630368100634908297790420022679987692474058643378717264280049959336720786120943722590106930957810133684707459304974315806414155469742460436421861417583200655107461457936648801073288906334647356127270058102056046727297 (-1823174739120902851521/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 909033087143723888798552486384906971631577383442671771273120113463839455935086955328140935812150224193518932955492516874116641274467699019099724023751557431404583882871137345972589479035476766545063506015237479689205773123044508002266954865611020 (-941321099717415848373/250000000000000000000:ℚ) true)))))))))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 87877268037807777095812423450551783851030161109777513285638496521784548811859713150067781164210265437403889480690574508292681075548377161932000833968392732364108733002812324541908123878569502960241658597676215203223154818618793507277156409835787 (-1881283219979817763353/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 35956304811423819689747963779589945403311215386761032963897280050318661407117836132063765403493137652033982922278798127481088452263044852463901227034878073984393065574171259955879792869199270690521210548989159826979866416081936758952079047770241 (-1880806631459675131089/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 8285289050505044160598388086763797481880832815718904844202174054030970230198564654160353260382231481534519513621502698648099952619850694233095752649975725125637864575315118502584189057 (-938272556703744516669/250000000000000000000:ℚ) true))))))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 825506933664333041614406354886923349594417623250017017519181864940350732392918604609998355794566378362141816237987939367236600879618765112414576210565336013728976819887778042461991041158823314369348971061516851538293546699639208045544521171108112 (-936498698336370783621/250000000000000000000:ℚ) true))
  (.split 0 false
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 873530286173110284722021312565405186326562986674914167917944718978974761188327875622150745454904738244094034376930827986281953037272841084007646241399362625377148482333073880480702514802530855952786501760475885310005545743727723668354941176414464 (-932540262562011977367/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1420251364579069165623347730508849725733989485846232959565097231715260251574739677470014941385577865294270718931942051473542283752900399725286336219721316065256787748941248384840905792291383808847769874469844441154555543082481966325592881639620864 (-927352828798214537859/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1363895572675398546930251107378557862589463667089488056867071112521941645441929413646395178189355728072938609071404897137123179786797940654148783595889585576708715970689725189243179077828283580054950129731393017574172085164063761162485206000656513 (-1861593436967663097201/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1352452348265978873431300712555059610937101925321212434910535312971372520977455172783969926559959355056310894229538123423207197259191544283338401542242071002348088129967036934552953970444793977249443266004542681985563582704040919327436793221369985 (-464915512484308713/125000000000000000:ℚ) true)))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1427911975472918465911677699420315685738107465363599546014130184599777098096871072721430801351790036874072218963030723688632244491913810118619458093446309908676764882471964786786285640626026472144493778036268104501928078295305138373844731422810241 (-367849722514456743/100000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1162429122289896377824165961192199573264457477699590941569755923753883371715048911032199012384047083935796722656653648829207922788898057750209762356095200732463213448657458422239445024206692705196222616716553593886079636681139229295826868222713985 (-939642444642891085149/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2140912913040700469308621413591883598955394159615467562250027738644596058367564353957181888875165525048882486838709355285795386340591262596117260415350998442726386012606319362040877150911838449614375194237980915428885005501730993654307219762708609 (-115426793612332966479/31250000000000000000:ℚ) true))))))))
  (.split 1 false
  (.split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 610139418330679415102124883276211184121372664397644259159863819508072498392706865963616652329044521025767228640829838450571017521211124414869977350457410829365375064950670428855920122941302145666360638104904032332774998082964912748468531637768321 (-1785748092322946798979/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 815211441239173433719009548060417315616793847869324510886338804860636989841123090685619283154148181350082759243659962817571578474548913926234916737252109882505355440081363173072288539351468360300581518609562646752692758125296957029373792643612801 (-1871536115699649555633/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1657481033155106891045812376651967932462114415170349138023000730170569477840638284884738967723656552497882936049703876308803097670080643782601990039642404795082027827670000738103497019919021758682713820284890911808150467832716725776214150788886657 (-1853854206847374591/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 414045668480606389185269427869949929879923907430770042957439327369157995109015345689690799114518492230440702948611714057333880362609777945562513338095315093207452021379375803829713777376580496453164960710989161567459054975648358625814072958472468 (-934086494718730128081/250000000000000000000:ℚ) true)))
  (.split 0 false
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 789320947730594214604828111784610327089504288906728854507087327966547045605174312073637755528389050363190137294767594635712450745200771730640358652450112536397397527528562182908276792309597668364202489992133565829540047902307761959582174477512834 (-1862264240176471722699/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 509399473029631763814213476710837707405466291951623736243794612132777595030421746453072181163904398530192248283277806439801594569467331984132125970640751338646940038836057768918457512716468051505402051540497567355654359293832447366974786393526401 (-371701610069693913/100000000000000000:ℚ) true)))
  (.split 1 true
  (.split 2 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1369894623769686063004694745999824476500662529124361336235418706354294776344006769904974515077903940043380049398355709796018571694848511595627112138319773299364896847601323735388505108237849129706322610117568822309318688299718774516987694739857682 (-931563106831748456259/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1405774948963698715254018400398339866355541274725907867952122282993652179347312854007143597232929219761294934332217460644799070375943952827386071069976490883809108129505507891647763940088876274020378356957925840371500649341601882245612182632825106 (-367829167965868233/100000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 1500164053315261037089978785345927961766749858116640511928122618305473006928030893733611863363027938855318489525640093571409673377984868651640770158460739569566964063976902642425036086528771163218321695553021434868632594602574326042102526319165714 (-930392746531784901/250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1165322858225246351416284940795213160369826410756844235578262510006911718708444782878801694438430402730478581074861351948730339487908110904937409023569774616078495003376572321939210898233403408477476015610646735967051054211856405443337922872770823 (-469824624075033608973/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2063575093705923805350183926122009590303625948365510023266978801137407664837903014590231079051270461939815612757463745775970025873301809039974330258287492145552476979934155200867213717322438872563399750194146385239446661384799615062671787171197058 (-184597122861730982091/50000000000000000000:ℚ) true)))))
  (.split 2 false
  (.split 2 true
  (.leaf (decodeClippedLeaf 12 135834413446177345621805142074312519766181769241046644675063987414581123379185810015708552211137675845592329766767935146749342275422278503045577853013637057398706970092691774842179858 (-94021343814019585173/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 4851957101731018546103645482014810113898449867182936132760495503754877113482045262776608562500482123495957764444285715562853209830179906949815048469830694824243022790339803609602617618 (-93541268555437264917/25000000000000000000:ℚ) true)))
  (.split 2 true
  (.leaf (decodeClippedLeaf 12 12302653795134468472611772035483018933395128104927789119983343033273218949323250714873160744421173607999658419739778151636667354649639668469100694479176425872846172991097133633090552082 (-2924382218206099077/781250000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 168079338181613479667653617590545964259376487564114192589620704617618156328301718274551725579164419667691564611032620230428200893079355063427407765516899811899781352454924377969447019057042304549694438148848601366256826397397770107474694879981697 (-939977273278469257323/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 71186264175848041553679997712714751092435132333339899733625861437472928563426088539851388404125026001697508728649694083146871375782530182845609526495535776806511127299428825201744384854373568183869170920221914619701622060386773065835100201976068 (-935575947173954736669/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 3949949126959404691329109874069265529902719419495864525220706267104786661849867224925097341442578456500403214588116476243708310606480544026879967034707639017361739893274521731527278721 (-470225161107739710303/125000000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤203) (j : Fin n) :
    Fin 203 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough192 : ∀ j : Fin 64,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough203 : ∀ j : Fin 11,((model.core.support (supportIndex 192 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h192 : j.val<192
  · let offset : Fin 64 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough192 offset
    rwa [atIndex] at valid
  by_cases h203 : j.val<203
  · let offset : Fin 11 := ⟨j.val-192,by omega⟩
    have atIndex : supportIndex 192 (by decide) offset=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have valid := supportThrough203 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 203 21 0 :=
  .leaf (decodeClippedLeaf 12 2806336466033552582849502073242766366540368546747802773256491521012863690129506644549019700330061951767202951121220000872143816008501174935738219552828865084709447094730956425737961728 (-459262216940329643049/125000000000000000000:ℚ) true)

private theorem packedTree0OK : packedTree0.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 203 21 0 :=
  .leaf (decodeClippedLeaf 16 551974849371295106936507391087528752889413368745395573146103601164388465378534478302862451816673127586340121278241602526436744026834960116982868764355804160340969202919920233474242585164047740043467577260342718717990173213480219279168290166833408 (-371978574325122513/100000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 203 21 0 :=
  .leaf (decodeClippedLeaf 16 1396879635381717327577949584038010087075713160645086717191986293365768078007291407056618171123565869131576138412204611899658120270704499547482456746087792491164903785659976040798121994445831170702880571164048025677208554825439002676356621656817920 (-470452172833351878009/125000000000000000000:ℚ) true)

private theorem packedTree2OK : packedTree2.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 203 21 0 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 983038253702492392705172952853645435032687383550994760630022794189950925290924219858840153255795362060993337836537143976511261670784645567119658349783461192940599993694515401456715226591881938728275661922361163875373828094270139405929078888628353 (-7284364867683121497/1953125000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1949650608492014706126741905763800398265920484619678962883250981789471722447797232990720298171113087811592956483290376650195480097096010945877115634535538091121278967984947063309748868758778544012910930464744665735876618946467746941863236987134081 (-37645644409923179823/10000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 203 21 0 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1724142684162626805035049210144716458387051898551968960764711980878276994142211372258671889984639051766855594848896350091302853581854258749909612808360723612008677265552375164088961622627866971243581498418929184513011878207847012075592323684188291 (-116396807405895249999/31250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 282072222637323022811609535461691441298387093932121040929091002803902520555779396644902256728213371432596231822004916276081700827813165479819518239668950374589068204185909951938497412678928604667517062563544859806935735172308860357756427798741256 (-1877251786408973899743/500000000000000000000:ℚ) true))

private theorem packedTree4OK : packedTree4.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 203 21 0 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1040798339864499794406135806514773516907236062110085052245684305506205122776557227316954733329356155110809505670323908518929776652041786821508061532434607118924309455093168208613216313613931082524211307518130167340794860048274178896785767615926403 (-375136091711036685063/100000000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 653510658660610905406879203267711495817618723112287039484037907179707514362517934924853770595400043813206283978406525598037757094311763584068655180921880909461149214538167100600390290339779740263786453974992577240316547901832285534313466411516168 (-114929906926095909/31250000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 316014395667466238332672664182273557795711231767675969581180783328204053396146288935473114223927758812878580873494239772521012602891237765745978711710643535188418412837538703405447995227389619549617026078161821550423985867771444565026291257868552 (-1821732361209011617239/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 908397255501845006632251817223636990468147631005542414138092630870745023379905163767407999846308717630428538910744050673053580477537852384006226499093397103805073827897983326442199410994906052116767558308975647895640547507109743917413175894503688 (-941320982240590162899/250000000000000000000:ℚ) true))))

private theorem packedTree5OK : packedTree5.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 203 21 0 :=
  .split 2 true packedTree4 packedTree5

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 203 21 0 :=
  .split 0 false packedTree3 packedTree6

private theorem packedTree7OK : packedTree7.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree6OK⟩

private def packedTree8 : ClippedChartTree 203 21 0 :=
  .split 2 true packedTree2 packedTree7

private theorem packedTree8OK : packedTree8.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 203 21 0 :=
  .split 2 false packedTree1 packedTree8

private theorem packedTree9OK : packedTree9.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 203 21 0 :=
  .split 1 false packedTree0 packedTree9

private theorem packedTree10OK : packedTree10.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 203 21 0 :=
  .leaf (decodeClippedLeaf 16 586285586480443217465116254776299508635457433650399661046310345912490024259771679130234442141769107585481275105667044245458141955900131964842750363927526578477695518976908219134827817327759893056339400923588206768791172948484640168522482104250497 (-93029238517441651611/25000000000000000000:ℚ) true)

private theorem packedTree11OK : packedTree11.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree12 : ClippedChartTree 203 21 0 :=
  .leaf (decodeClippedLeaf 16 1316208303722197178542725516386904526469429056810656425647787948821149432742188879877874614477220973569770801155452674602717592316812147593381320751269700105997585201606148264205121019522704921398281602652985927289627989447960653931078608405766274 (-187931712518790825597/50000000000000000000:ℚ) true)

private theorem packedTree12OK : packedTree12.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 203 21 0 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1190875861643955103178918766952855104059530112988111222680256353312557872553236944294768757376387097040799721877148116657665812733961670027542877591231139114814108248332832012563930284088491816955946368379858025903943180125434494659528094377857153 (-186499289148523748637/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1949785088798721576030106724486648926831760632083228572126734532284682716685344724446705168503058282690358806460978952406884380937900811732177177517074080764525941933774298685123462223322306989664135453862907193194462319317233789159768101322928258 (-941095999602918710589/250000000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 203 21 0 :=
  .leaf (decodeClippedLeaf 16 611959030909844886300011484768814653076265622834123323331522780481498589952432660212534580659435138221261315614963080943133847274940930097526326448695850304571638587152997834245529533713298426493292584355146114876664568616450779977842670639554689 (-233599347169406601/62500000000000000:ℚ) true)

private theorem packedTree14OK : packedTree14.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree15 : ClippedChartTree 203 21 0 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 951337627492914373932639514539808885650644321014250313363216175097231919963180709440920498906611630334766589808534597187108822109656834287368112729116362321515016992888055470290258387252070371169200491115817824327540185983929805388391129670111362 (-1875792227299674277767/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 311466471214134045272571689296371293101106585549065032888306146910961861025066136657819804077923973844866040668423970329888166435353940008822197093315956656250982231153482358416356453367313604322058676955149495947932731407967233620495262254190721 (-1874412156142995277707/500000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 224693750066941558918764827081630368100634908297790420022679987692474058643378717264280049959336720786120943722590106930957810133684707459304974315806414155469742460436421861417583200655107461457936648801073288906334647356127270058102056046727297 (-1823174739120902851521/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 909033087143723888798552486384906971631577383442671771273120113463839455935086955328140935812150224193518932955492516874116641274467699019099724023751557431404583882871137345972589479035476766545063506015237479689205773123044508002266954865611020 (-941321099717415848373/250000000000000000000:ℚ) true))))

private theorem packedTree15OK : packedTree15.check model (((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree16 : ClippedChartTree 203 21 0 :=
  .split 2 false packedTree14 packedTree15

private theorem packedTree16OK : packedTree16.check model ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree14OK,packedTree15OK⟩

private def packedTree17 : ClippedChartTree 203 21 0 :=
  .split 1 false packedTree13 packedTree16

private theorem packedTree17OK : packedTree17.check model (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree13OK,packedTree16OK⟩

private def packedTree18 : ClippedChartTree 203 21 0 :=
  .split 2 true packedTree12 packedTree17

private theorem packedTree18OK : packedTree18.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 203 21 0 :=
  .split 2 false packedTree11 packedTree18

private theorem packedTree19OK : packedTree19.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 203 21 0 :=
  .split 0 false
  (.leaf (decodeClippedLeaf 16 87877268037807777095812423450551783851030161109777513285638496521784548811859713150067781164210265437403889480690574508292681075548377161932000833968392732364108733002812324541908123878569502960241658597676215203223154818618793507277156409835787 (-1881283219979817763353/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 35956304811423819689747963779589945403311215386761032963897280050318661407117836132063765403493137652033982922278798127481088452263044852463901227034878073984393065574171259955879792869199270690521210548989159826979866416081936758952079047770241 (-1880806631459675131089/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 8285289050505044160598388086763797481880832815718904844202174054030970230198564654160353260382231481534519513621502698648099952619850694233095752649975725125637864575315118502584189057 (-938272556703744516669/250000000000000000000:ℚ) true)))

private theorem packedTree20OK : packedTree20.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true)=true := by
  decide +kernel

private def packedTree21 : ClippedChartTree 203 21 0 :=
  .split 1 false packedTree19 packedTree20

private theorem packedTree21OK : packedTree21.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree19OK,packedTree20OK⟩

private def packedTree22 : ClippedChartTree 203 21 0 :=
  .split 0 false packedTree10 packedTree21

private theorem packedTree22OK : packedTree22.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree10OK,packedTree21OK⟩

private def packedTree23 : ClippedChartTree 203 21 0 :=
  .leaf (decodeClippedLeaf 16 825506933664333041614406354886923349594417623250017017519181864940350732392918604609998355794566378362141816237987939367236600879618765112414576210565336013728976819887778042461991041158823314369348971061516851538293546699639208045544521171108112 (-936498698336370783621/250000000000000000000:ℚ) true)

private theorem packedTree23OK : packedTree23.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree24 : ClippedChartTree 203 21 0 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 873530286173110284722021312565405186326562986674914167917944718978974761188327875622150745454904738244094034376930827986281953037272841084007646241399362625377148482333073880480702514802530855952786501760475885310005545743727723668354941176414464 (-932540262562011977367/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1420251364579069165623347730508849725733989485846232959565097231715260251574739677470014941385577865294270718931942051473542283752900399725286336219721316065256787748941248384840905792291383808847769874469844441154555543082481966325592881639620864 (-927352828798214537859/250000000000000000000:ℚ) true))

private theorem packedTree24OK : packedTree24.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree25 : ClippedChartTree 203 21 0 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1363895572675398546930251107378557862589463667089488056867071112521941645441929413646395178189355728072938609071404897137123179786797940654148783595889585576708715970689725189243179077828283580054950129731393017574172085164063761162485206000656513 (-1861593436967663097201/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1352452348265978873431300712555059610937101925321212434910535312971372520977455172783969926559959355056310894229538123423207197259191544283338401542242071002348088129967036934552953970444793977249443266004542681985563582704040919327436793221369985 (-464915512484308713/125000000000000000:ℚ) true))

private theorem packedTree25OK : packedTree25.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree26 : ClippedChartTree 203 21 0 :=
  .split 2 false
  (.leaf (decodeClippedLeaf 16 1427911975472918465911677699420315685738107465363599546014130184599777098096871072721430801351790036874072218963030723688632244491913810118619458093446309908676764882471964786786285640626026472144493778036268104501928078295305138373844731422810241 (-367849722514456743/100000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 1162429122289896377824165961192199573264457477699590941569755923753883371715048911032199012384047083935796722656653648829207922788898057750209762356095200732463213448657458422239445024206692705196222616716553593886079636681139229295826868222713985 (-939642444642891085149/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2140912913040700469308621413591883598955394159615467562250027738644596058367564353957181888875165525048882486838709355285795386340591262596117260415350998442726386012606319362040877150911838449614375194237980915428885005501730993654307219762708609 (-115426793612332966479/31250000000000000000:ℚ) true)))

private theorem packedTree26OK : packedTree26.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree27 : ClippedChartTree 203 21 0 :=
  .split 2 true packedTree25 packedTree26

private theorem packedTree27OK : packedTree27.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree25OK,packedTree26OK⟩

private def packedTree28 : ClippedChartTree 203 21 0 :=
  .split 0 false packedTree24 packedTree27

private theorem packedTree28OK : packedTree28.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree24OK,packedTree27OK⟩

private def packedTree29 : ClippedChartTree 203 21 0 :=
  .split 1 false packedTree23 packedTree28

private theorem packedTree29OK : packedTree29.check model (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree23OK,packedTree28OK⟩

private def packedTree30 : ClippedChartTree 203 21 0 :=
  .split 1 true packedTree22 packedTree29

private theorem packedTree30OK : packedTree30.check model ((tailRatioRanges (1:ℚ)).bisect 0 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree22OK,packedTree29OK⟩

private def packedTree31 : ClippedChartTree 203 21 0 :=
  .split 1 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 610139418330679415102124883276211184121372664397644259159863819508072498392706865963616652329044521025767228640829838450571017521211124414869977350457410829365375064950670428855920122941302145666360638104904032332774998082964912748468531637768321 (-1785748092322946798979/500000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 815211441239173433719009548060417315616793847869324510886338804860636989841123090685619283154148181350082759243659962817571578474548913926234916737252109882505355440081363173072288539351468360300581518609562646752692758125296957029373792643612801 (-1871536115699649555633/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1657481033155106891045812376651967932462114415170349138023000730170569477840638284884738967723656552497882936049703876308803097670080643782601990039642404795082027827670000738103497019919021758682713820284890911808150467832716725776214150788886657 (-1853854206847374591/500000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 414045668480606389185269427869949929879923907430770042957439327369157995109015345689690799114518492230440702948611714057333880362609777945562513338095315093207452021379375803829713777376580496453164960710989161567459054975648358625814072958472468 (-934086494718730128081/250000000000000000000:ℚ) true))

private theorem packedTree31OK : packedTree31.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree32 : ClippedChartTree 203 21 0 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 789320947730594214604828111784610327089504288906728854507087327966547045605174312073637755528389050363190137294767594635712450745200771730640358652450112536397397527528562182908276792309597668364202489992133565829540047902307761959582174477512834 (-1862264240176471722699/500000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 509399473029631763814213476710837707405466291951623736243794612132777595030421746453072181163904398530192248283277806439801594569467331984132125970640751338646940038836057768918457512716468051505402051540497567355654359293832447366974786393526401 (-371701610069693913/100000000000000000:ℚ) true))

private theorem packedTree32OK : packedTree32.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree33 : ClippedChartTree 203 21 0 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1369894623769686063004694745999824476500662529124361336235418706354294776344006769904974515077903940043380049398355709796018571694848511595627112138319773299364896847601323735388505108237849129706322610117568822309318688299718774516987694739857682 (-931563106831748456259/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1405774948963698715254018400398339866355541274725907867952122282993652179347312854007143597232929219761294934332217460644799070375943952827386071069976490883809108129505507891647763940088876274020378356957925840371500649341601882245612182632825106 (-367829167965868233/100000000000000000:ℚ) true))

private theorem packedTree33OK : packedTree33.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 false false)=true := by
  decide +kernel

private def packedTree34 : ClippedChartTree 203 21 0 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 1500164053315261037089978785345927961766749858116640511928122618305473006928030893733611863363027938855318489525640093571409673377984868651640770158460739569566964063976902642425036086528771163218321695553021434868632594602574326042102526319165714 (-930392746531784901/250000000000000000:ℚ) true))
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1165322858225246351416284940795213160369826410756844235578262510006911718708444782878801694438430402730478581074861351948730339487908110904937409023569774616078495003376572321939210898233403408477476015610646735967051054211856405443337922872770823 (-469824624075033608973/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2063575093705923805350183926122009590303625948365510023266978801137407664837903014590231079051270461939815612757463745775970025873301809039974330258287492145552476979934155200867213717322438872563399750194146385239446661384799615062671787171197058 (-184597122861730982091/50000000000000000000:ℚ) true)))

private theorem packedTree34OK : packedTree34.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 1 true false).bisect 2 false true)=true := by
  decide +kernel

private def packedTree35 : ClippedChartTree 203 21 0 :=
  .split 2 false packedTree33 packedTree34

private theorem packedTree35OK : packedTree35.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree33OK,packedTree34OK⟩

private def packedTree36 : ClippedChartTree 203 21 0 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 12 135834413446177345621805142074312519766181769241046644675063987414581123379185810015708552211137675845592329766767935146749342275422278503045577853013637057398706970092691774842179858 (-94021343814019585173/25000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 4851957101731018546103645482014810113898449867182936132760495503754877113482045262776608562500482123495957764444285715562853209830179906949815048469830694824243022790339803609602617618 (-93541268555437264917/25000000000000000000:ℚ) true))

private theorem packedTree36OK : packedTree36.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 false false)=true := by
  decide +kernel

private def packedTree37 : ClippedChartTree 203 21 0 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 12 12302653795134468472611772035483018933395128104927789119983343033273218949323250714873160744421173607999658419739778151636667354649639668469100694479176425872846172991097133633090552082 (-2924382218206099077/781250000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 168079338181613479667653617590545964259376487564114192589620704617618156328301718274551725579164419667691564611032620230428200893079355063427407765516899811899781352454924377969447019057042304549694438148848601366256826397397770107474694879981697 (-939977273278469257323/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 71186264175848041553679997712714751092435132333339899733625861437472928563426088539851388404125026001697508728649694083146871375782530182845609526495535776806511127299428825201744384854373568183869170920221914619701622060386773065835100201976068 (-935575947173954736669/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 12 3949949126959404691329109874069265529902719419495864525220706267104786661849867224925097341442578456500403214588116476243708310606480544026879967034707639017361739893274521731527278721 (-470225161107739710303/125000000000000000000:ℚ) true))))

private theorem packedTree37OK : packedTree37.check model ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 false true)=true := by
  decide +kernel

private def packedTree38 : ClippedChartTree 203 21 0 :=
  .split 2 false packedTree36 packedTree37

private theorem packedTree38OK : packedTree38.check model (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 0 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree36OK,packedTree37OK⟩

private def packedTree39 : ClippedChartTree 203 21 0 :=
  .split 1 true packedTree35 packedTree38

private theorem packedTree39OK : packedTree39.check model ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree35OK,packedTree38OK⟩

private def packedTree40 : ClippedChartTree 203 21 0 :=
  .split 0 false packedTree32 packedTree39

private theorem packedTree40OK : packedTree40.check model (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree32OK,packedTree39OK⟩

private def packedTree41 : ClippedChartTree 203 21 0 :=
  .split 1 false packedTree31 packedTree40

private theorem packedTree41OK : packedTree41.check model ((tailRatioRanges (1:ℚ)).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree31OK,packedTree40OK⟩

private def packedTree42 : ClippedChartTree 203 21 0 :=
  .split 0 true packedTree30 packedTree41

private theorem packedTree42OK : packedTree42.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree30OK,packedTree41OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree42 from rfl]
  exact packedTree42OK

private theorem numeric310Collision2S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision2S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  have mainPos (i : Fin 3) : 0<signedPair X model.core.signs i (model.core.orders i 0) :=
    (mul_pos hd (raw_pair_positive chart.pOne hk (hA.trans_lt (by norm_num)) X ordered.raw i)).trans_le
      (ordered.main i)
  apply numeric310Collision2S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  exact Fin.elim0 j


end HlawkaSchatten.MiddlePrimal.Checked2




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked62

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[813070402604735121738170116763592388996039007059801153910312406753866144772798217660310856719131126753341667858365735355636046599799733679012018068044274101377462829706461304906431270628179522847709447527735162989822209862564495486780445479489884099861377949746825462612605941060804265160966045540195584595784950038329846759009275798230199045772609571757934351539344385230118528015997010260643055637816226050057264,
  611938135225950484096261791296102763732237538617977812977209783337653104237076687734528008226134891011085289471479996581072812678890718789864027420332529995726335588106068867971437489915276304785159406263917601704891181139802228984343373183291050162827764736735175713506168143181726782605530956648094451246085991950030944442618302738832908529547050821895887429514811686485104511674824356811418249678700152673224714,
  727744649328757418516817411717525412854017918869826040009390747537514937951542762766716353570873613988732380313783918566199050183348324777549523343467206475901165160562704886072394056381156399533128907266665713111824744208586129950987870264952498138039839584500268836332803566218858334322831201950624221669908947294178577061155090479657544841227700570581097264380464443868823265396263806368099993092157877211002242,
  1085282934884423106959843394327188332754856848541800831369819755786825379331259763406770500245897982777071843322697008639885895899542449313374172506312038320450450560494575472733828630408350097277303617876464381530029910919422895009798601992067567432762092326878300121123098917621715251080799169936966367372043757991817344827930763972912011327638418941214954106422663240656240780070277552286573024245538032187589959,
  610975027396906498114363287105764567486876170516121282712193506433664714305133383562797302895784858640143854064142094446026294167765412891081422500956685812649853360114566703643598604937179772071775295665130506796473590141955554969944406398060388839606109374208089020348633475919647645360541855091547336627662243215826309154078006821146522815183760768426767845022742222963554574334932519100540164962426171880606462,
  785897903037632708595957672057519639383757614002392693137602156009074827577033322611504544465402878734720305187141710221124744586027178891805700456665961895486206742460546697544399058427480695828943181460967761685151747075652740260089286827436153780987821649104805956353873348782173839644647529575665034145639654341227817598628851865836661885456559517670177849004092295892902526487017717731803163318771598573986041,
  614685120282920485004598648954951145198580712935291558638572908089179567226528935977432578885360683680491911921812192634385363780863770548539865412937055913194772893646122082678204245149535095213521346546028059886970621379286508223388472356630824069898177118478877413319647100435543015005345146789476266766931729575096410517748500653785196505937925811971170971627183140116094314331275285069598219839905475552086341,
  727345556749263214201255117545810334218953724997602773890149997978405412895670608048293626350839539065992477154041445077117866266449421481908733572391137689319460892430893109857722165849652005965484972726180441505314611687162480746995159891814838329693740285651370626061287410474029758459957263856227608657041177961105989691390990151504708095151427197411989923030720260046854321177740856067697297685541797316812713,
  716449417329698679106752330105984947706613545524660041059642810051916506838432516222336210469854219721424919924665921772733268871077749660604289162522213940016650545850217477723090752353189105974572024482309743384735775709719282738733749007401123804661967449326803826389950190989714451225376175447043499337614307670341896871762512206674185207725462926368632435330624919457624432156166596200487085350996821743617073,
  586813583753904237406464181781648834065264130963232711570052807547239367145902951250510164518349225368261974287234968087897051254746592321408006478964082416088323764543272224927700226489215761569551036064794284362727073050758211256942474414707081900457909176908886658605073080187489824872829325652804979854889022756197896659344455489722917316133132485887986471630082904745834216859078955245508286712453278094270410,
  6193504065105007562436368341277849157188690986061128694100673968478645784684211060898238007261556069083649725226634599009221581194388178098101711294785630775476843891745586651238433]

private def model : ClippedChartReplay 64 167 20 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,1,2]],![![true,true,true],![true,false,true],![true,false,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(43677920893/2500000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4737102348877/5000000000000:ℚ),(28473661157/125000000000:ℚ),(1731305419/100000000000:ℚ)⟩⟩,⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9725095476493/10000000000000:ℚ),(318582444401/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1337464551873/1250000000000:ℚ),(0:ℚ),(0:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(40552199863/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8743014689303/10000000000000:ℚ),(202405709499/625000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(7408090339123/10000000000000:ℚ),(79649450891/156250000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(15951385087/20000000000:ℚ),(266277021479/625000000000:ℚ),(148451924913/1250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(825628950101/1000000000000:ℚ),(1018341926331/2500000000000:ℚ),(6355360333/78125000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1893529030137/2500000000000:ℚ),(1018341926331/2500000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(34005881379/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/2500000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(34005881379/2500000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 167 20 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 12 3503614132861495433166318422223890868714158603164748142198997230069950936085885616739349338572581772838739265175361068259752753569612578035263205573955767200249834952577336160529526913 (-115061971481872867371/31250000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 455208076935783779462996680260653636309691094625717377163513824655578539902255422972438977190591139676673485420635700078889520360317441780305468595816822721601789378504077689442508466110704609774952749826407233336648485654841255070334043692753025 (-928788484619974629897/250000000000000000000:ℚ) true))
  (.split 1 true
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1454507585460842247744057223513477262252642172073238967488926902949365941451694143660535802366980649512413767941595169931307997545231902632714776264263496386590080732543083687600412651684855169583307746932839322062488924241759700135949103811608705 (-235369343478689108463/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1830389107038663073940027551161359753492848984285820170564315057495830516494770319419930783046438269716912829885681045587436736429588092544683105559369624384898066831797746675038855587328591406928281811474579634297944550995063450431934937471148161 (-465535858174838653407/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1430321160343835520960625829531093282420153341398063577419823636251712438506252119578063001664425508982999228732097243952404606458827228404996499297833073556628551568435706585128348135262085373545419727145451795260243540393117136969754057886146689 (-941531941483061725827/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 601340530488660497132264392353587067788635493277669885094029379387248909367392052279274476061693333301070803177571551213565098797034436481176699868131112656298338141769515712693980399931645905988062198290864024871741535194165329256317789675270402 (-938460186412743240237/250000000000000000000:ℚ) true)))
  (.split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1955936462347710069528823347488567200529878465334724461870264485865440534519176767474653862259335631812700258619918462109467422542201770816837790179492123583851197196588704370243046815969274877325058336088802208888819441214231263787777313937064066 (-462216235871966153067/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1803847283964035910424355707430857371380059905709683820359493584684703153238585994645767370725721196713871970290622115907776989858059691728067292047943826266893074834666676510524946627504123427675762615255416908013294249559359954043959204659200130 (-939192975862231976817/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1264255406957943457630044902551259433338615259024126239506495773160549563945905050540513477324806811860699450855769467365186517885043038906562637870651950618810141502986625768803866829550937519972833728638153354239236305547464173040735572495704193 (-926251536923693159349/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1746974330237846538086608368193082697623588164229361468506840612324501384635642482944029762448378280227837731426692576004817339413202961717704509280700707154213742249998672094257566756147468145142046611216805652293718940498904274427969940390445186 (-1875440211311684854629/500000000000000000000:ℚ) true))))))
  (.split 1 true
  (.split 1 false
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 475461832165548702395509936551861490483291082121908416881415508126092823096364243749467379552220615616491707517264408709072312629705790856173985491788896507397832895243747354680418032496403271203341951814014644856067656678614993008807267948273793 (-46283507364362083677/12500000000000000000:ℚ) true))
  (.split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1448447271983952619865775685075760970043613626828102662327503264431383794091128580735318611078611045276386650082341153800138038211630817786551881807296568148278322515078365119715955087918853932449768450568924534032646173192328662196938797018165377 (-1882928301379289802057/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1852641807970134496631591116802551998574594691230713812752829948297533534646669255145830810007657708441753860353157629227306273233354922109100321141151435280804261410161934231394285160582479694597625734749600740032207513510144071940194462135476485 (-232541086972014815049/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1428571692150871656067727913071194595933504920419459591195028807693274991743651906839510967030137714450172262308270645811328607835490458336198776365817097205671166830219398024601208264367387630205053245040950907859569235881478942229601011880374401 (-941532500787516759873/250000000000000000000:ℚ) true))))
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1990597374402309950973890837327796868456451272894134268829773753988576609138129699061564459188202286467505480143264397927612053992604220222326868614960539807021915670681479969616024731390465036746725726908827171708861266225443549792646247439548546 (-919877222476598977983/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2028942703041183430084307514245859134351807513438700169327791203337608284749671946274762493047662978304097642757564546934685698811614914618118069994110360055299203991190513333881874572190634532066216718377894069781594528469254616615246143955173506 (-937867929896746156407/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1457413589500871645444462931861628599858738582975210399819395720580344947424719804694649584396930845519144615162652258374640079141622407184030498958517211021321372856553620908442138923134552728693935362211863965492144013551731832747392826377924737 (-57709501330570113/15625000000000000:ℚ) true)))))
  (.split 2 true
  (.split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 290862150334947020369002133152786511713380048515985926305334772793656876679469499636411489271966046127178604642219240899254875819721280352260992391729516403137366074197796983204727823562499934205860390011609113538000599382762455237656210748919937 (-187748884100154414411/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 276553398816859548576960533945351974225485382423007692298209748105988117920242830161481989415347304063651095325155198356143636230707855260216926309274494884457021640531711219313172300128589615020910706631889065733656732051737859873651703966486657 (-58483931145197637237/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 242178299740275354143759069414814111465240973550183130241549641543110417124495017517469472643599816044257815904142883476955545228975997828277862057581576075915226369614822698312334669401170063439485827393018878718284416792831403964654302329520257 (-235234126731336984363/62500000000000000000:ℚ) true)))
  (.split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1616769705457541879686619236399429540360070463162631984511000487606208317915474185059625681967776256298668070669352903246488707736648903630515705166569741274800545324364468582330344931004150619163152222163673539914653667250059336690677439254229122 (-1852187686989601881/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1937611716808901144463553360466766777687842679295686613359239653269657598313109632422938105360488250101481054418154922318208756262399986553280208406098842295828170647791673412267517034611003663564266440271953684894802321109569595339863559694295170 (-470702572891997734857/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1637371499784385300515353747336219902535240785854044422331988269435073090630130362678718633339225866297613839218077246108606188372085715762778138832521069697400000613123479553157725238128766473637855365933313386940742902557616760307991514244735105 (-117438384485426758779/31250000000000000000:ℚ) true)))))
  (.split 2 true
  (.split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1153880936162395192066795783839736122429798576923241804405063114960255071949607629639628471555961604014478341390144868801126008866573964724987872927282050167444023829813534509750402877594464533067418830272691140671304489196598809729088894674751761 (-926873607718295450421/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1653963837870282222716979341686731188552382585482540969807801732968186527395474939661680777909631065720227281566170619377830182235581563712596925174271540914427073853281073974741726707827829935489952272756538178976199575064925475150060453435617410 (-926276885399099067/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1986449635002676249859412731842419999595692471293466959148691065167152751033364128876107619157218057135832751358604041367909500327029873274193339476805905082996367272832046827575401203201681865855800827064841673350816627582573632148620234599989378 (-941192683593350673/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1608831277993609568962957507649273550451579658301411278188755271606984703639734859039934550640086751271658472670863539035284980581530762885560111064068703668066918271325577787021567571976484662050355418601518621731190997536699351778444881551859841 (-116801582928459162207/31250000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 805153210311938079602641977942383980191634506257017805098737408529081904213220220621249767349246556252505856194533671297671107842290926790198914420120075919082960697216378412833972412678244003033447248181433219733330420067579601281500068921204866 (-186673047782018466687/50000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 663749967854787383925468877624737587439661227768576999150950557492035104010624186563129773155349331982361443085313980434718371913858069720176965352732207314932494239842819591561942933762903800675566186725791484900677227899404180927954330378432642 (-235370775885495020709/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 589951145086399190515999687350957879346719039031671721253969770680966129377670192001451988765352944107201715198893264098280694517448101372948797736109449753205571841631611040890087689361459419566306844578733223429351791292321050665733622991904898 (-188248179844621890873/50000000000000000000:ℚ) true))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private def supportIndex {n : ℕ} (start : ℕ) (bound : start+n≤167) (j : Fin n) :
    Fin 167 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le bound⟩

private theorem supportThrough64 : ∀ j : Fin 64,((model.core.support (supportIndex 0 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough128 : ∀ j : Fin 64,((model.core.support (supportIndex 64 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem supportThrough167 : ∀ j : Fin 39,((model.core.support (supportIndex 128 (by decide) j)).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases h64 : j.val<64
  · let offset : Fin 64 := ⟨j.val-0,by omega⟩
    have atIndex : supportIndex 0 (by decide) offset=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have valid := supportThrough64 offset
    rwa [atIndex] at valid
  by_cases h128 : j.val<128
  · let offset : Fin 64 := ⟨j.val-64,by omega⟩
    have atIndex : supportIndex 64 (by decide) offset=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have valid := supportThrough128 offset
    rwa [atIndex] at valid
  by_cases h167 : j.val<167
  · let offset : Fin 39 := ⟨j.val-128,by omega⟩
    have atIndex : supportIndex 128 (by decide) offset=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have valid := supportThrough167 offset
    rwa [atIndex] at valid
  omega

private def packedTree0 : ClippedChartTree 167 20 4 :=
  .leaf (decodeClippedLeaf 12 3503614132861495433166318422223890868714158603164748142198997230069950936085885616739349338572581772838739265175361068259752753569612578035263205573955767200249834952577336160529526913 (-115061971481872867371/31250000000000000000:ℚ) true)

private theorem packedTree0OK : packedTree0.check model (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 167 20 4 :=
  .leaf (decodeClippedLeaf 16 455208076935783779462996680260653636309691094625717377163513824655578539902255422972438977190591139676673485420635700078889520360317441780305468595816822721601789378504077689442508466110704609774952749826407233336648485654841255070334043692753025 (-928788484619974629897/250000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 167 20 4 :=
  .split 2 true
  (.split 0 true
  (.leaf (decodeClippedLeaf 16 1454507585460842247744057223513477262252642172073238967488926902949365941451694143660535802366980649512413767941595169931307997545231902632714776264263496386590080732543083687600412651684855169583307746932839322062488924241759700135949103811608705 (-235369343478689108463/62500000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1830389107038663073940027551161359753492848984285820170564315057495830516494770319419930783046438269716912829885681045587436736429588092544683105559369624384898066831797746675038855587328591406928281811474579634297944550995063450431934937471148161 (-465535858174838653407/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1430321160343835520960625829531093282420153341398063577419823636251712438506252119578063001664425508982999228732097243952404606458827228404996499297833073556628551568435706585128348135262085373545419727145451795260243540393117136969754057886146689 (-941531941483061725827/250000000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 601340530488660497132264392353587067788635493277669885094029379387248909367392052279274476061693333301070803177571551213565098797034436481176699868131112656298338141769515712693980399931645905988062198290864024871741535194165329256317789675270402 (-938460186412743240237/250000000000000000000:ℚ) true))

private theorem packedTree2OK : packedTree2.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 167 20 4 :=
  .split 2 true
  (.split 0 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1955936462347710069528823347488567200529878465334724461870264485865440534519176767474653862259335631812700258619918462109467422542201770816837790179492123583851197196588704370243046815969274877325058336088802208888819441214231263787777313937064066 (-462216235871966153067/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1803847283964035910424355707430857371380059905709683820359493584684703153238585994645767370725721196713871970290622115907776989858059691728067292047943826266893074834666676510524946627504123427675762615255416908013294249559359954043959204659200130 (-939192975862231976817/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1264255406957943457630044902551259433338615259024126239506495773160549563945905050540513477324806811860699450855769467365186517885043038906562637870651950618810141502986625768803866829550937519972833728638153354239236305547464173040735572495704193 (-926251536923693159349/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1746974330237846538086608368193082697623588164229361468506840612324501384635642482944029762448378280227837731426692576004817339413202961717704509280700707154213742249998672094257566756147468145142046611216805652293718940498904274427969940390445186 (-1875440211311684854629/500000000000000000000:ℚ) true))

private theorem packedTree3OK : packedTree3.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 1 true true)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 167 20 4 :=
  .split 1 true packedTree2 packedTree3

private theorem packedTree4OK : packedTree4.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree3OK⟩

private def packedTree5 : ClippedChartTree 167 20 4 :=
  .split 0 false packedTree1 packedTree4

private theorem packedTree5OK : packedTree5.check model (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree4OK⟩

private def packedTree6 : ClippedChartTree 167 20 4 :=
  .split 1 false packedTree0 packedTree5

private theorem packedTree6OK : packedTree6.check model ((tailRatioRanges (1:ℚ)).bisect 2 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree5OK⟩

private def packedTree7 : ClippedChartTree 167 20 4 :=
  .leaf (decodeClippedLeaf 16 475461832165548702395509936551861490483291082121908416881415508126092823096364243749467379552220615616491707517264408709072312629705790856173985491788896507397832895243747354680418032496403271203341951814014644856067656678614993008807267948273793 (-46283507364362083677/12500000000000000000:ℚ) true)

private theorem packedTree7OK : packedTree7.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false).bisect 0 false false)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 167 20 4 :=
  .split 0 true
  (.leaf (decodeClippedLeaf 16 1448447271983952619865775685075760970043613626828102662327503264431383794091128580735318611078611045276386650082341153800138038211630817786551881807296568148278322515078365119715955087918853932449768450568924534032646173192328662196938797018165377 (-1882928301379289802057/500000000000000000000:ℚ) true))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1852641807970134496631591116802551998574594691230713812752829948297533534646669255145830810007657708441753860353157629227306273233354922109100321141151435280804261410161934231394285160582479694597625734749600740032207513510144071940194462135476485 (-232541086972014815049/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1428571692150871656067727913071194595933504920419459591195028807693274991743651906839510967030137714450172262308270645811328607835490458336198776365817097205671166830219398024601208264367387630205053245040950907859569235881478942229601011880374401 (-941532500787516759873/250000000000000000000:ℚ) true)))

private theorem packedTree8OK : packedTree8.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree9 : ClippedChartTree 167 20 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1990597374402309950973890837327796868456451272894134268829773753988576609138129699061564459188202286467505480143264397927612053992604220222326868614960539807021915670681479969616024731390465036746725726908827171708861266225443549792646247439548546 (-919877222476598977983/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 2028942703041183430084307514245859134351807513438700169327791203337608284749671946274762493047662978304097642757564546934685698811614914618118069994110360055299203991190513333881874572190634532066216718377894069781594528469254616615246143955173506 (-937867929896746156407/250000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1457413589500871645444462931861628599858738582975210399819395720580344947424719804694649584396930845519144615162652258374640079141622407184030498958517211021321372856553620908442138923134552728693935362211863965492144013551731832747392826377924737 (-57709501330570113/15625000000000000:ℚ) true))

private theorem packedTree9OK : packedTree9.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree10 : ClippedChartTree 167 20 4 :=
  .split 2 true packedTree8 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree8OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 167 20 4 :=
  .split 0 false packedTree7 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree7OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 167 20 4 :=
  .split 1 true
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 290862150334947020369002133152786511713380048515985926305334772793656876679469499636411489271966046127178604642219240899254875819721280352260992391729516403137366074197796983204727823562499934205860390011609113538000599382762455237656210748919937 (-187748884100154414411/50000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 276553398816859548576960533945351974225485382423007692298209748105988117920242830161481989415347304063651095325155198356143636230707855260216926309274494884457021640531711219313172300128589615020910706631889065733656732051737859873651703966486657 (-58483931145197637237/15625000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 242178299740275354143759069414814111465240973550183130241549641543110417124495017517469472643599816044257815904142883476955545228975997828277862057581576075915226369614822698312334669401170063439485827393018878718284416792831403964654302329520257 (-235234126731336984363/62500000000000000000:ℚ) true))

private theorem packedTree12OK : packedTree12.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree13 : ClippedChartTree 167 20 4 :=
  .split 0 true
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1616769705457541879686619236399429540360070463162631984511000487606208317915474185059625681967776256298668070669352903246488707736648903630515705166569741274800545324364468582330344931004150619163152222163673539914653667250059336690677439254229122 (-1852187686989601881/500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1937611716808901144463553360466766777687842679295686613359239653269657598313109632422938105360488250101481054418154922318208756262399986553280208406098842295828170647791673412267517034611003663564266440271953684894802321109569595339863559694295170 (-470702572891997734857/125000000000000000000:ℚ) true)))
  (.leaf (decodeClippedLeaf 16 1637371499784385300515353747336219902535240785854044422331988269435073090630130362678718633339225866297613839218077246108606188372085715762778138832521069697400000613123479553157725238128766473637855365933313386940742902557616760307991514244735105 (-117438384485426758779/31250000000000000000:ℚ) true))

private theorem packedTree13OK : packedTree13.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree14 : ClippedChartTree 167 20 4 :=
  .split 2 true packedTree12 packedTree13

private theorem packedTree14OK : packedTree14.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree12OK,packedTree13OK⟩

private def packedTree15 : ClippedChartTree 167 20 4 :=
  .split 1 false packedTree11 packedTree14

private theorem packedTree15OK : packedTree15.check model (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree11OK,packedTree14OK⟩

private def packedTree16 : ClippedChartTree 167 20 4 :=
  .split 0 true
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 1153880936162395192066795783839736122429798576923241804405063114960255071949607629639628471555961604014478341390144868801126008866573964724987872927282050167444023829813534509750402877594464533067418830272691140671304489196598809729088894674751761 (-926873607718295450421/250000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 1653963837870282222716979341686731188552382585482540969807801732968186527395474939661680777909631065720227281566170619377830182235581563712596925174271540914427073853281073974741726707827829935489952272756538178976199575064925475150060453435617410 (-926276885399099067/250000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1986449635002676249859412731842419999595692471293466959148691065167152751033364128876107619157218057135832751358604041367909500327029873274193339476805905082996367272832046827575401203201681865855800827064841673350816627582573632148620234599989378 (-941192683593350673/250000000000000000:ℚ) true))))
  (.leaf (decodeClippedLeaf 16 1608831277993609568962957507649273550451579658301411278188755271606984703639734859039934550640086751271658472670863539035284980581530762885560111064068703668066918271325577787021567571976484662050355418601518621731190997536699351778444881551859841 (-116801582928459162207/31250000000000000000:ℚ) true))

private theorem packedTree16OK : packedTree16.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree17 : ClippedChartTree 167 20 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 805153210311938079602641977942383980191634506257017805098737408529081904213220220621249767349246556252505856194533671297671107842290926790198914420120075919082960697216378412833972412678244003033447248181433219733330420067579601281500068921204866 (-186673047782018466687/50000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 663749967854787383925468877624737587439661227768576999150950557492035104010624186563129773155349331982361443085313980434718371913858069720176965352732207314932494239842819591561942933762903800675566186725791484900677227899404180927954330378432642 (-235370775885495020709/62500000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 589951145086399190515999687350957879346719039031671721253969770680966129377670192001451988765352944107201715198893264098280694517448101372948797736109449753205571841631611040890087689361459419566306844578733223429351791292321050665733622991904898 (-188248179844621890873/50000000000000000000:ℚ) true)))

private theorem packedTree17OK : packedTree17.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree18 : ClippedChartTree 167 20 4 :=
  .split 2 true packedTree16 packedTree17

private theorem packedTree18OK : packedTree18.check model (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree16OK,packedTree17OK⟩

private def packedTree19 : ClippedChartTree 167 20 4 :=
  .split 1 true packedTree15 packedTree18

private theorem packedTree19OK : packedTree19.check model ((tailRatioRanges (1:ℚ)).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree15OK,packedTree18OK⟩

private def packedTree20 : ClippedChartTree 167 20 4 :=
  .split 2 false packedTree6 packedTree19

private theorem packedTree20OK : packedTree20.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree19OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree20 from rfl]
  exact packedTree20OK

private theorem numeric310Collision62S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision62S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision62S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal.Checked62




open HlawkaSchatten HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
  HlawkaSchatten.MiddlePrimal HlawkaSchatten.Threshold HlawkaSchatten.LinearCertificate

namespace HlawkaSchatten.MiddlePrimal.Checked106

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 16000000

private def supportWords : Array ℕ := #[587994967810897545194455821948694069241604191004666543059582488649016091901137975598986348403722343423678938468641098734304350340699245792580263731031282447011990425276958868349868829006173949411554292494259199778196707338007635240220713146453242840987224607447956146846638597173509063242574767600990487709291436137447690732305261383032700458593363387622439638658714241158727662640165084892035364651087018466168206,
  755172062135787878943946295651005884030209720146281292435928055794770473612376679599052018604248862146539427895796615620471370774745122313867027434374761919916828755012130880757263485950216329573952936105015618780914052477533913616009582156950408052733907486343641358705043480240006504987289514101949774590037915995668148794728035844302752941346013961233075405815348326041937278349755527889612746020889828506144010,
  899264610104785287991473016897762047949349540369478839856847953516641855198137074392298254009438141014077158784561469136110242305197498335710162815430514223246968152842467841238619616158499200373938993451777208339261062781271858228539939309180877959916863687581679156868486803177182327652736819285353189518111746989107123055272695277769371524863940032644863946015035708017268237698336266755699118559181289179462058,
  1324515139213130965684783629547309988591840198540695796834091635910684044039993326679517362847409408789095862343044796717735534119]

private def model : ClippedChartReplay 64 53 11 4 where
  core := ⟨⟨(112769/100000:ℚ),(1204569/500000:ℚ),(877/1250:ℚ),(2505655196147/10000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩,![![0,1,2],![0,1,2],![0,2,1]],![![true,true,true],![false,true,true],![false,true,true]],
    (fun j => decodeChartSupport supportGrid310SharedP16D5N64 (by decide) (16/11:ℚ) supportWords[j.val/16]! (j.val%16)),
    Fin.elim0,asRow 0⟩
  caps := ![⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1252827598073/5000000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(181130182647/2500000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(3215952149593/5000000000000:ℚ),(337456049689/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8218865534443/10000000000000:ℚ),(535848707713/1250000000000:ℚ),(1747469418119/10000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8432287490823/10000000000000:ℚ),(1018341926331/2500000000000:ℚ),(230745071499/5000000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3573154107851/5000000000000:ℚ),(1018341926331/2500000000000:ℚ),(75836217331/250000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(115031263503/250000000000:ℚ),(280516803489/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2881404785607/5000000000000:ℚ),(115031263503/250000000000:ℚ),(972266125733/2500000000000:ℚ)⟩⟩,⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3919028768973/5000000000000:ℚ),(381146319203/1250000000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(1575440452599/2500000000000:ℚ),(79649450891/156250000000:ℚ),(668536800113/2500000000000:ℚ)⟩⟩,⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(880779160719/1250000000000:ℚ),(115031263503/250000000000:ℚ),(544458220887/2500000000000:ℚ)⟩⟩]
  capPower := ![![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩,⟨(0:ℚ),(0:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩],![⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(583145619711/5000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩],![⟨(409911324411/1000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(583145619711/5000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(409911324411/1000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(409911324411/1000000000000:ℚ)⟩]]
  bank := ![asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ),asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ)]

private def tree : ClippedChartTree 53 11 4 :=
  .split 2 false
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 134122891433076197683436766230035403286913433322684708696668099289130353470469658106217417013960520374200508851274659466907198075924884580178151404872514519206549264846265457249666932267530941474047273458479119052004417068267375270576171285143681 (-861246936027579398451/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3069396258956447727972485413943241318426738935579467819509000432836395884875905917586611330600307485617213925828235442560944952521099413153710991013842349012236396007070434810268602481975099698946137861427511816049412717306987516830416044597383297 (-1859444330470086182919/500000000000000000000:ℚ) true)))
  (.split 1 false
  (.leaf (decodeClippedLeaf 16 3026706979383865619718482410386203957641363006952846483569836325073826521500847874749464100438070100075286722780692474363330494166380662259360845990694276677566626715597166915575884064021063517834543397342851293032500620867488663039854748598341761 (-186434691023854156839/50000000000000000000:ℚ) true))
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 3065314678762514784492337202986933554224348239856805910995575144605280865747265816692599923812303111568865307558674601037332311507764408708420961470690037293133044698514467855552212796044046239704898805891594164070652625914516138628646513643278465 (-234814655016365233701/62500000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2993458644511781051959362645150838342262475291888833540490014079430624730223955483967129171182990477928936499965582957665141816322308396753854076853644304620629042179126548292681641552019889876201510457524085941073925990573005620369349123032731777 (-469039003601221408971/125000000000000000000:ℚ) true))
  (.split 0 false
  (.leaf (decodeClippedLeaf 16 778188463212520254892263702875351656150355140127073799619807728640344445861849791615292222817013702388801557395004223357878977918722233761661284709179330448293268355909521252061753206484118651965152135480550353713337597854462720061943015998382209 (-1862028719672441582931/500000000000000000000:ℚ) true))
  (.split 0 true
  (.split 2 true
  (.leaf (decodeClippedLeaf 16 2496242259695954271711226882074969428499398479254523879614679886586335657254481725205074098200709442598736300501104530450823341432978736558834370109932021150151045883078302669462430286883947332771402339164170426263738824235300513324511856347771009 (-470249929334775229917/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2462127343416909157593397911193335832717991876116178786191388200623894746261539015498832578994400894990397665486234005579162053334340101710878427147914431591320246252418387388880528470166721840938096996490020527320487289879071739518050084622192769 (-466563709039739439/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 334907745718266213945100421789996057470064373467690348851012182680149837596500469958225502828722956430146336183625885915619291350028346255015875677497994812572337975279751458548971298998339424849069887805339603444268704853524288075937596048461953 (-1864515171578547924681/500000000000000000000:ℚ) true))))
  (.split 2 true
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2397134701631324965745663154135766109248091020021772215617628819404173166310090575912572221076835466676691159091667019614138371052061280585453712086909573645174816906798723072545614589753063538221850968504673225071004154917570536702647949440032897 (-924965942319360129/250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1153645029104900702247915095105130423410518165283891790979662767518887687397111614808095800537384576290644608736186906353470718391485774147708137638618938472931589282093795265346918890542486052499735473923470946179923128643914451369900153206165765 (-936827497023374050587/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1557721129694105116620483735394600304858567411714582989441693462708905740969463214630567774097781176660659787518890951803808802523960099176702394652895953166566667143479763933745958846752289814632476909038236189547419494881384816022858818335420677 (-466936380227664052683/125000000000000000000:ℚ) true))))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2484156952381124146507334298079136572572148501883174916241577608914383658823189321139761885281726139074782737143059756126453530803507091097693403821448977344517187495803156982427783831559108910438374810571893477347469674707931285650736214084378885 (-470599429823180807937/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 403029196994891255292012841754665581321902226731586357757603721892826909805969969538777633353069928559869372900673338380511007970457568882215909946765108073858591695261684299520150190372968101292641370138552297208898134872111343042772995658072194 (-467295019523699592177/125000000000000000000:ℚ) true)))))))))

private theorem cap_checked : ∀ j,ClippedCapPowers.Valid (model.capPower j) (model.caps j) (31/10:ℚ) := by
  decide +kernel

private theorem support_checked : ∀ j,((model.core.support j).witness).Valid supportGrid310SharedP16D5N64 (16/11:ℚ) := by
  decide +kernel

private def packedTree0 : ClippedChartTree 53 11 4 :=
  .split 1 false
  (.leaf (decodeClippedLeaf 16 134122891433076197683436766230035403286913433322684708696668099289130353470469658106217417013960520374200508851274659466907198075924884580178151404872514519206549264846265457249666932267530941474047273458479119052004417068267375270576171285143681 (-861246936027579398451/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 3069396258956447727972485413943241318426738935579467819509000432836395884875905917586611330600307485617213925828235442560944952521099413153710991013842349012236396007070434810268602481975099698946137861427511816049412717306987516830416044597383297 (-1859444330470086182919/500000000000000000000:ℚ) true))

private theorem packedTree0OK : packedTree0.check model ((tailRatioRanges (1:ℚ)).bisect 2 false false)=true := by
  decide +kernel

private def packedTree1 : ClippedChartTree 53 11 4 :=
  .leaf (decodeClippedLeaf 16 3026706979383865619718482410386203957641363006952846483569836325073826521500847874749464100438070100075286722780692474363330494166380662259360845990694276677566626715597166915575884064021063517834543397342851293032500620867488663039854748598341761 (-186434691023854156839/50000000000000000000:ℚ) true)

private theorem packedTree1OK : packedTree1.check model (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false)=true := by
  decide +kernel

private def packedTree2 : ClippedChartTree 53 11 4 :=
  .leaf (decodeClippedLeaf 16 3065314678762514784492337202986933554224348239856805910995575144605280865747265816692599923812303111568865307558674601037332311507764408708420961470690037293133044698514467855552212796044046239704898805891594164070652625914516138628646513643278465 (-234814655016365233701/62500000000000000000:ℚ) true)

private theorem packedTree2OK : packedTree2.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree3 : ClippedChartTree 53 11 4 :=
  .leaf (decodeClippedLeaf 16 2993458644511781051959362645150838342262475291888833540490014079430624730223955483967129171182990477928936499965582957665141816322308396753854076853644304620629042179126548292681641552019889876201510457524085941073925990573005620369349123032731777 (-469039003601221408971/125000000000000000000:ℚ) true)

private theorem packedTree3OK : packedTree3.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false)=true := by
  decide +kernel

private def packedTree4 : ClippedChartTree 53 11 4 :=
  .leaf (decodeClippedLeaf 16 778188463212520254892263702875351656150355140127073799619807728640344445861849791615292222817013702388801557395004223357878977918722233761661284709179330448293268355909521252061753206484118651965152135480550353713337597854462720061943015998382209 (-1862028719672441582931/500000000000000000000:ℚ) true)

private theorem packedTree4OK : packedTree4.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false)=true := by
  decide +kernel

private def packedTree5 : ClippedChartTree 53 11 4 :=
  .split 2 true
  (.leaf (decodeClippedLeaf 16 2496242259695954271711226882074969428499398479254523879614679886586335657254481725205074098200709442598736300501104530450823341432978736558834370109932021150151045883078302669462430286883947332771402339164170426263738824235300513324511856347771009 (-470249929334775229917/125000000000000000000:ℚ) true))
  (.split 1 true
  (.leaf (decodeClippedLeaf 16 2462127343416909157593397911193335832717991876116178786191388200623894746261539015498832578994400894990397665486234005579162053334340101710878427147914431591320246252418387388880528470166721840938096996490020527320487289879071739518050084622192769 (-466563709039739439/125000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 334907745718266213945100421789996057470064373467690348851012182680149837596500469958225502828722956430146336183625885915619291350028346255015875677497994812572337975279751458548971298998339424849069887805339603444268704853524288075937596048461953 (-1864515171578547924681/500000000000000000000:ℚ) true)))

private theorem packedTree5OK : packedTree5.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false)=true := by
  decide +kernel

private def packedTree6 : ClippedChartTree 53 11 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2397134701631324965745663154135766109248091020021772215617628819404173166310090575912572221076835466676691159091667019614138371052061280585453712086909573645174816906798723072545614589753063538221850968504673225071004154917570536702647949440032897 (-924965942319360129/250000000000000000:ℚ) true))
  (.split 2 false
  (.leaf (decodeClippedLeaf 16 1153645029104900702247915095105130423410518165283891790979662767518887687397111614808095800537384576290644608736186906353470718391485774147708137638618938472931589282093795265346918890542486052499735473923470946179923128643914451369900153206165765 (-936827497023374050587/250000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 1557721129694105116620483735394600304858567411714582989441693462708905740969463214630567774097781176660659787518890951803808802523960099176702394652895953166566667143479763933745958846752289814632476909038236189547419494881384816022858818335420677 (-466936380227664052683/125000000000000000000:ℚ) true)))

private theorem packedTree6OK : packedTree6.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true false)=true := by
  decide +kernel

private def packedTree7 : ClippedChartTree 53 11 4 :=
  .split 1 true
  (.leaf (decodeClippedLeaf 16 2484156952381124146507334298079136572572148501883174916241577608914383658823189321139761885281726139074782737143059756126453530803507091097693403821448977344517187495803156982427783831559108910438374810571893477347469674707931285650736214084378885 (-470599429823180807937/125000000000000000000:ℚ) true))
  (.leaf (decodeClippedLeaf 16 403029196994891255292012841754665581321902226731586357757603721892826909805969969538777633353069928559869372900673338380511007970457568882215909946765108073858591695261684299520150190372968101292641370138552297208898134872111343042772995658072194 (-467295019523699592177/125000000000000000000:ℚ) true))

private theorem packedTree7OK : packedTree7.check model ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 true true)=true := by
  decide +kernel

private def packedTree8 : ClippedChartTree 53 11 4 :=
  .split 2 true packedTree6 packedTree7

private theorem packedTree8OK : packedTree8.check model (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree6OK,packedTree7OK⟩

private def packedTree9 : ClippedChartTree 53 11 4 :=
  .split 0 true packedTree5 packedTree8

private theorem packedTree9OK : packedTree9.check model ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree5OK,packedTree8OK⟩

private def packedTree10 : ClippedChartTree 53 11 4 :=
  .split 0 false packedTree4 packedTree9

private theorem packedTree10OK : packedTree10.check model (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree4OK,packedTree9OK⟩

private def packedTree11 : ClippedChartTree 53 11 4 :=
  .split 1 true packedTree3 packedTree10

private theorem packedTree11OK : packedTree11.check model ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree3OK,packedTree10OK⟩

private def packedTree12 : ClippedChartTree 53 11 4 :=
  .split 2 true packedTree2 packedTree11

private theorem packedTree12OK : packedTree12.check model (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree2OK,packedTree11OK⟩

private def packedTree13 : ClippedChartTree 53 11 4 :=
  .split 1 false packedTree1 packedTree12

private theorem packedTree13OK : packedTree13.check model ((tailRatioRanges (1:ℚ)).bisect 2 false true)=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree1OK,packedTree12OK⟩

private def packedTree14 : ClippedChartTree 53 11 4 :=
  .split 2 false packedTree0 packedTree13

private theorem packedTree14OK : packedTree14.check model (tailRatioRanges (1:ℚ))=true := by
  exact Bool.and_eq_true_iff.mpr ⟨packedTree0OK,packedTree13OK⟩

private theorem tree_checked : tree.check model (tailRatioRanges (1:ℚ))=true := by
  rw [show tree=packedTree14 from rfl]
  exact packedTree14OK

private theorem numeric310Collision106S0Grouped4Support16 (p : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (chart : ChartFacts model.core.parameters p X model.core.orders model.core.signs)
    (mainPos : ∀ i,0<signedPair X model.core.signs i (model.core.orders i 0))
    (bank : ∀ j,(model.bank j).eval (chartPoint p X)≤(model.bank j).bound)
    (ranges : (tailRatioRanges (1:ℚ)).Contains X model.core.orders model.core.signs) : False := by
  have pPositive : 1<p := (show (1:ℝ)<(31/10 : ℝ) by norm_num).trans_le hL
  have hCore : ChartReplayFacts model.core p (31/10:ℚ) (16/5:ℚ) (16/11:ℚ) supportGrid310SharedP16D5N64 X := by
    refine ⟨chart,pPositive,by norm_num,by norm_num,(by simpa using hL),(by simpa using hU),by norm_num,by norm_num,
      by norm_num,by decide,supportGridValid310SharedP16D5N64,support_checked,(fun j => Fin.elim0 j),mainPos,?_⟩
    simp only [model,asRow,Row.eval]
    simp
  exact tree.sound ⟨hCore,cap_checked,bank⟩ ranges tree_checked




private theorem physical310Collision106S0Grouped4Support16 (p K : ℝ) (hL : (31/10 : ℝ)≤p) (hU : p≤(16/5 : ℝ)) (X : Matrix3)
    (ordered : OrderedChart p (model.core.parameters.k:ℝ) (model.core.parameters.A:ℝ)
      (model.core.parameters.d:ℝ) X model.core.orders model.core.signs) (failure : tripleDeficit p K X<0) (cut : SmallRowCutAt p K) : False := by
  have hA : (model.core.parameters.A:ℝ)≤3*(401523/500000) := by
    change (((1204569/500000:ℚ):ℚ):ℝ)≤3*(401523/500000)
    norm_num
  have hk : (1:ℝ)<model.core.parameters.k := by
    change (1:ℝ)<(((112769/100000:ℚ):ℚ):ℝ)
    norm_num
  have hd : (0:ℝ)<model.core.parameters.d := by
    change (0:ℝ)<(((877/1250:ℚ):ℚ):ℝ)
    norm_num
  have firstEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)=(12505655196147/10000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)=(12505655196147/10000000000000 : ℝ)
    norm_num
  have secondEq : (1:ℝ)+(model.core.parameters.firstTail:ℝ)+(model.core.parameters.secondTail:ℝ)=(7126562307133/5000000000000 : ℝ) := by
    change (1:ℝ)+(((2505655196147/10000000000000:ℚ):ℚ):ℝ)+(((1747469418119/10000000000000:ℚ):ℚ):ℝ)=(7126562307133/5000000000000 : ℝ)
    norm_num
  have chart := chartFacts_of_triangle_powers (a := (31/10 : ℝ)) (by norm_num) hL hk hd
    (hA.trans_lt (by norm_num)) (by rw [firstEq]; norm_num) (by rw [secondEq]; norm_num)
    (by rw [firstEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12505655196147/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(31/10:ℚ)) ⟨12505655196147, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H))
    (by rw [secondEq]; exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(7126562307133/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(31/10:ℚ)) ⟨7126562307133, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)) ordered
  obtain ⟨mainPos,small⟩ := ordered_chart_small_row_bank chart hk hd hA failure cut
  apply numeric310Collision106S0Grouped4Support16 p hL hU X chart mainPos ?_ (RatioRanges.start_contains chart)
  intro j
  let rowOk (r : Row 16) := r.eval (chartPoint p X)≤r.bound
  change rowOk _
  fin_cases j
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 0
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 1 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 1
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(-1:ℚ),(0:ℚ),(0:ℚ),(19/500:ℚ),(0:ℚ)]) (0:ℚ))=smallRow310Rule 2 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact small 2
  · change rowOk (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))
    have h : (asRow (![(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ),(0:ℚ)]) (0:ℚ))=asRow 0 := by
      congr 1
      funext i
      fin_cases i <;> decide +kernel
    rw [h]
    exact (by simp only [rowOk,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero,le_refl])


end HlawkaSchatten.MiddlePrimal.Checked106



open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.MiddlePrimal


theorem solution :
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,true],![true,false,true]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) ∧
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,true],![true,false,true]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) ∧
  (∀ (p K : ℝ), (31/10:ℝ)≤p → p≤(16/5:ℝ) → ∀ X : Matrix3,
    OrderedChart p (((112769/100000:ℚ):ℝ)) (((1204569/500000:ℚ):ℝ))
      (((877/1250:ℚ):ℝ)) X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,true,true]] →
    tripleDeficit p K X<0 → SmallRowCutAt p K → False) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked2.physical310Collision2S0Grouped4Support16 p hpL hpU X ordered
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked62.physical310Collision62S0Grouped4Support16 p K hpL hpU X ordered failure cut
  · intro p K hpL hpU X ordered failure cut
    exact HlawkaSchatten.MiddlePrimal.Checked106.physical310Collision106S0Grouped4Support16 p K hpL hpU X ordered failure cut

#print axioms solution
