-- Prove2me | solution 1 for sudoku16_xor_84_weight_case_59_physical_sources_18432_20479
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-12-02T14:01:12.001773+00:00
-- url     : https://prove2.me/submissions/7bd07328-0acd-4e60-a38d-76b10511aca5

import Definitions.hex_74.hex_ad.Def_sudoku16_xor_84_initial_clause_check
import Definitions.hex_96.hex_3b.Def_sudoku16_xor_84_weight_case_59_clause_satisfied
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option Elab.async false

private def route18432Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x24340ca0002e8ca002348ca022068ca022248ca008b40ca015c00ca007500ca else 0x4660ca024460ca024640ca011c40ca001e40ca01c0c0ca0142c0ca02c140ca) else (if k<3 then 0x308cca02102cca02220cca0088a4ca00c4c0ca0046c0ca02c440ca004740ca else 0x4704ca024604ca026404ca001c0cca000c2cca02c00cca01c084ca00038cca)) else (if k<6 then (if k<5 then 0x30444ca000664ca020644ca00406cca0048c4ca004164ca020344ca004684ca else 0x25818c2034880c200d0b0c200f030c2000c4cca00844cca0006c4ca001c44ca) else (if k<7 then 0x300f0c2026418c2034c00c2026c00c2026510c2002598c2030c30c2024198c2 else 0xcf0c2002cc0c20025c0c20034c0c2001a58c2002ac0c20221c0c20030f0c2))) else (if k<12 then (if k<10 then (if k<9 then 0xc484c2004584c2002c84c2022c04c2002a94c20054c0c20244c0c2010cd0c2 else 0x4aa0ba01c180ba01d080ba014380ba000c4cc2002c44c20048c4c2034044c2) else (if k<11 then 0x22c20ba02a420ba021620ba023420ba00c188ba00c0a8ba00c128ba02c028ba else 0x34600ba00a488ba009c08ba00ac08ba002e80ba00b480ba001f00ba021e00ba)) else (if k<14 then (if k<13 then 0x2c140ba024340ba034240ba0002e8ba0022c8ba00c488ba004780ba01d400ba else 0xec0ba001e40ba038440ba001740ba02c048ba006148ba00c1c0ba01c0c0ba) else (if k<15 then 0x80acba00038cba02880cba02802cba00c448ba005540ba004740ba001c48ba else 0x1c0cba000784ba038404ba003424ba02c00cba01c084ba004384ba01c024ba))))
def route18432 (i : Nat) := (route18432Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit18432 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (18432+x)) (route18432 x)
private theorem certificate18432 : (List.range 128).all audit18432=true := by decide +kernel
private theorem block18432 (j : Nat) (low : 18432≤j) (high : j<18560) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-18432<128 := by omega
  have same : 18432+(j-18432)=j := by omega
  have ok:=List.all_eq_true.mp certificate18432 (j-18432) (List.mem_range.mpr lt)
  exact ⟨route18432 (j-18432), by simpa only [audit18432,same] using ok⟩
private def route18560Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x844cba00c0c4ba024244ba00034cba0002e4ba038044ba001344ba005504ba else 0x26510b2002598b2003488b2030c30b2024198b2025820b2034820b2036800b2) else (if k<3 then 0x31f0009032f0009034f0009038f0009035700090300f0b2004598b2026c00b2 else 0x27700010367000100fb000102f30001006460b2002cc0b20025c0b2026048b2)) else (if k<6 then (if k<5 then 0x6844b2006064b2004c84b2004584b2002c84b2022c04b200488cb2014894b2 else 0x34300aa034220aa01445532004475320005c4b2000c64b2002c44b20048c4b2) else (if k<7 then 0x1d080aa02c820aa016900aa024b00aa016820aa01c300aa02c120aa01c220aa else 0x18700aa019600aa00b600aa021620aa00c0a8aa02c028aa02e008aa01c180aa))) else (if k<12 then (if k<10 then (if k<9 then 0x34600aa009488aa00a488aa00b408aa00b480aa003580aa021e00aa019500aa else 0x15c00aa00c700aa01d400aa00f400aa01e400aa02e400aa007500aa007420aa) else (if k<11 then 0x26d8009036a80090002e8aa008348aa02a048aa0029c0aa0181c0aa008b40aa else 0x4b40aa00c340aa02c140aa01c240aa02e040aa034240aa02678009016b8009)) else (if k<14 then (if k<13 then 0x2c048aa004168aa014068aa006068aa00c1c0aa01c0c0aa0142c0aa0042e0aa else 0x4468aa02c440aa034440aa004660aa001c48aa000ec0aa0085c0aa0016c0aa) else (if k<15 then 0x80acaa00038caa00822caa02802caa00112caa02220caa0088a4aa003824aa else 0x1c084aa01d004aa01c024aa016b8001032b8001027a800101ea8001036a8001))))
def route18560 (i : Nat) := (route18560Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit18560 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (18560+x)) (route18560 x)
private theorem certificate18560 : (List.range 128).all audit18560=true := by decide +kernel
private theorem block18560 (j : Nat) (low : 18560≤j) (high : j<18688) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-18560<128 := by omega
  have same : 18560+(j-18560)=j := by omega
  have ok:=List.all_eq_true.mp certificate18560 (j-18560) (List.mem_range.mpr lt)
  exact ⟨route18560 (j-18560), by simpa only [audit18560,same] using ok⟩
private def route18688Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x2c84aa001684aa001c24aa003424aa00c08caa00c02caa01402caa0048a4aa else 0x4704aa015404aa004624aa001c0caa00842caa00142caa01240caa00062caa) else (if k<3 then 0x26caa0001e4aa0110c4aa001344aa00640caa004684aa01c404aa02c404aa else 0x5844aa01c044aa00c244aa02c044aa034044aa006064aa00034caa00304caa)) else (if k<6 then (if k<5 then 0x2e020a2034300a200844caa0005c4aa011444aa030444aa0048c4aa00c844aa else 0x2c028a200c8a0a20058a0a20248a0a201c180a200ca20a202d100a201e020a2) else (if k<7 then 0xae00a2001e20a2032c00a202a420a2003700a200c0a8a2006908a200c128a2 else 0x2e400a2005520a2007500a2007420a2034600a2008628a2008f00a2009e00a2))) else (if k<12 then (if k<10 then (if k<9 then 0x8b40a2011340a2030340a2015c00a201d400a200f400a202d400a200c620a2 else 0x3174009019b4009019d4009026d400903954009020268a2022248a20112c0a2) else (if k<11 then 0x2e040a2024340a20196c009029cc00901b4c0090398c0090368c00901f0c009 else 0x1e40a2001740a2004948a202c048a200c1c0a20241c0a20142c0a202c140a2)) else (if k<14 then (if k<13 then 0x4468a200c4c0a2004660a20084c8a2001c48a2008648a2000ec0a20025c0a2 else 0x80aca200092ca202180ca200822ca200302ca20088a4a20208a4a2022284a2) else (if k<15 then 0x19b400101b3400101b94001019e400103964001027a400101ba4001036a4001 else 0xf8c0010178c00101d8c00102d8c0010398c00102e8c0010368c00101f0c001))))
def route18688 (i : Nat) := (route18688Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit18688 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (18688+x)) (route18688 x)
private theorem certificate18688 : (List.range 128).all audit18688=true := by decide +kernel
private theorem block18688 (j : Nat) (low : 18688≤j) (high : j<18816) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-18688<128 := by omega
  have same : 18688+(j-18688)=j := by omega
  have ok:=List.all_eq_true.mp certificate18688 (j-18688) (List.mem_range.mpr lt)
  exact ⟨route18688 (j-18688), by simpa only [audit18688,same] using ok⟩
private def route18816Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x196c001019ac001016ac001026ac0010272c00101b2c001019cc00101b4c001 else 0x2c00ca20048a4a201c084a2024184a201d004a201c024a2026204a20195c001) else (if k<3 then 0x4704a2004624a2001c0ca200142ca200062ca2003424a2020624a200c02ca2 else 0x1c044a202c044a200034ca200026ca20201c4a2001344a200448ca2005c04a2)) else (if k<6 then (if k<5 then 0x844ca2000cc4a20005c4a20006c4a2000664a200484ca200c04ca2005844a2 else 0xc1889a00c0a89a01c1809a00cb009a024b009a0258209a01e2009a000c4ca2) else (if k<7 then 0x1e209a021c209a021e009a020e209a02b4009a0117009a0216209a0234209a else 0xe889a0094889a00a4889a00b4089a000f809a002e809a009e009a02ac009a))) else (if k<12 then (if k<10 then (if k<9 then 0x121c09a0303409a034c009a01d4009a00f4009a02e4009a0074209a0346009a else 0x396200901ba2009039a2009000ac89a0021c89a0002e89a0202689a0188c09a) else (if k<11 then 0x3a4600903a86009011f2009030f200903872009029b20090395200901f12009 else 0x309e0090311e00902176009021b6009028b6009011d6009021d600903866009)) else (if k<14 then (if k<13 then 0xc1c09a01c0c09a0142c09a0042e09a02c1409a0243409a020de00900a9e009 else 0x46609a000ec09a0085c09a0016c09a011c409a001e409a0017409a02c0489a) else (if k<15 then 0x2220c9a0088a49a0044c89a004c489a0044689a02c4409a0055409a0074409a else 0xfa2001017a200101ba200101da200102da2001039a200101108c9a02880c9a))))
def route18816 (i : Nat) := (route18816Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit18816 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (18816+x)) (route18816 x)
private theorem certificate18816 : (List.range 128).all audit18816=true := by decide +kernel
private theorem block18816 (j : Nat) (low : 18816≤j) (high : j<18944) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-18816<128 := by omega
  have same : 18816+(j-18816)=j := by omega
  have ok:=List.all_eq_true.mp certificate18816 (j-18816) (List.mem_range.mpr lt)
  exact ⟨route18816 (j-18816), by simpa only [audit18816,same] using ok⟩
private def route18944Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x1b520010395200101b92001015e2001019e2001016e200101d6200103962001 else 0x398a00101e8a001030f20010347200100bb2001029b200100f3200101d32001) else (if k<3 then 0x73a00101e1a0010076a001007aa001016aa00101caa001034aa00101d8a001 else 0x7a6001025a600100ea600101aa600101ca6001038a6001025c600102786001)) else (if k<6 then (if k<5 then 0x1e0e00102176001018b6001028b600100e3600103a1600101c6600103866001 else 0x5ce0010078e0010238e00100e8e0010268e00101c8e0010348e0010388e001) else (if k<7 then 0x18ae0010072e0010132e0010252e0010312e00100e2e0010162e00101a2e001 else 0x1c0849a01d0049a01c0249a00a9e00100e1e00101a1e001021ae001012ae001))) else (if k<12 then (if k<10 then (if k<9 then 0x842c9a00142c9a00062c9a0007849a0034249a00c02c9a02c00c9a01402c9a else 0x442c9a0046849a005c049a0055049a0047049a0046249a001c0c9a002c0c9a) else (if k<11 then 0x484c9a00c04c9a00c0c49a02c0449a0070449a00034c9a00026c9a0002e49a else 0x1438092024b00920258209201c3009201e0209200046c9a0006c49a0284449a)) else (if k<14 then (if k<13 then 0x34889200ae0092021c2092019500920097009201870092003700920048a892 else 0x112c09201834092015c0092034c009200f4009202e400920075009203460092) else (if k<15 then 0x38d100900f91009031e1009026e1009032e1009017a1009036a1009000ac892 else 0x22e9009013a900901aa9009022f1009030f100902671009025d1009026d1009))))
def route18944 (i : Nat) := (route18944Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit18944 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (18944+x)) (route18944 x)
private theorem certificate18944 : (List.range 128).all audit18944=true := by decide +kernel
private theorem block18944 (j : Nat) (low : 18944≤j) (high : j<19072) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-18944<128 := by omega
  have same : 18944+(j-18944)=j := by omega
  have ok:=List.all_eq_true.mp certificate18944 (j-18944) (List.mem_range.mpr lt)
  exact ⟨route18944 (j-18944), by simpa only [audit18944,same] using ok⟩
private def route19072Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x9b5009029550090385500903625009010f900902479009012b9009012e9009 else 0x394300901b830090056d0090246d0090232d0090252d00901b0d00903075009) else (if k<3 then 0x243409203424092010d700903827009011c700902993009019a3009029c3009 else 0x4ac09201c0c0920241c0920142c0920340c0920042e09202c1409202e04092)) else (if k<6 then (if k<5 then 0x1c4892000ec0920025c092011c4092001e4092001740920049489202c04892 else 0x80ac9202220c920088a4920208a4920044c892004468920244c09201544092) else (if k<7 then 0x2e91001016e1001026e1001017a100102da1001035a100101ea1001036a1001 else 0x3589001016b1001034b1001026d100101e510010365100100f9100101e91001))) else (if k<12 then (if k<10 then (if k<9 then 0x12e900101569001013a900101aa900101b2900101d2900102b8900102d89001 else 0x1b85001012790010147900102479001012b9001025390010345900103499001) else (if k<11 then 0x1b0d00101d0d00102935001013a5001019a5001039250010362500101785001 else 0xcad00100b2d00100d2d0010322d001012cd0010194d0010384d00100b8d001)) else (if k<14 then (if k<13 then 0xc9d00100d1d0010321d001004ed0010056d001009ad00100aad001012ad001 else 0x174300101b4300100f8300101b830010398300101e8300101f030010129d001) else (if k<15 then 0x2993001019a3001029a3001016a300100f2300101d2300102d23001019c3001 else 0xb8b00100d8b00101c8b0010348b00101d0b0010350b0010390b001021d3001))))
def route19072 (i : Nat) := (route19072Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit19072 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (19072+x)) (route19072 x)
private theorem certificate19072 : (List.range 128).all audit19072=true := by decide +kernel
private theorem block19072 (j : Nat) (low : 19072≤j) (high : j<19200) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-19072<128 := by omega
  have same : 19072+(j-19072)=j := by omega
  have ok:=List.all_eq_true.mp certificate19072 (j-19072) (List.mem_range.mpr lt)
  exact ⟨route19072 (j-19072), by simpa only [audit19072,same] using ok⟩
private def route19200Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x170700101e0700103a0700101c1b001003ab001021ab00100acb00100b4b001 else 0x162700101c270010342700103827001014c7001016470010078700101387001) else (if k<3 then 0x32f0010122f00100c2f001008cf00100c8f0010130f0010320f00100e27001 else 0x62c920034249200c02c9202c00c9201c0849201d004920046f001008af001)) else (if k<6 then (if k<5 then 0x242449200034c9200026c9200640c9200468492001c0c9200142c9200340c92 else 0x1c4492001544920206449200484c9200406c9200c0c4920150449200606492) else (if k<7 then 0x258188a0249808a0348808a0051a08a02e8008a00f0308a00046c92000cc492 else 0x265108a0164308a0025988a0224988a020cb08a030c308a032c008a0241988a))) else (if k<12 then (if k<10 then (if k<9 then 0xa8c08a002ac08a00b0d08a0030f08a0300f08a0220e08a0264188a026c008a else 0x32b0809034b0809038b080903a30809029e080903660809001a588a0212588a) else (if k<11 then 0x1d48809035488090364880901788809012f0809018f080900b7080901370809 else 0x394480903984809010f8809030b88090269880903518809026c8809032c8809)) else (if k<14 then (if k<13 then 0x1934809018d48090195480902a948090389480900ba4809029c4809038c4809 else 0x29c280902b4280903982809010f480900974809022b4809024b4809030b4809) else (if k<15 then 0x3846809038868090303a8090311a8090162a809015528090299280903192809 else 0x876809020b680902836809028968090381680902866809018a680902c26809))))
def route19200 (i : Nat) := (route19200Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit19200 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (19200+x)) (route19200 x)
private theorem certificate19200 : (List.range 128).all audit19200=true := by decide +kernel
private theorem block19200 (j : Nat) (low : 19200≤j) (high : j<19328) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-19200<128 := by omega
  have same : 19200+(j-19200)=j := by omega
  have ok:=List.all_eq_true.mp certificate19200 (j-19200) (List.mem_range.mpr lt)
  exact ⟨route19200 (j-19200), by simpa only [audit19200,same] using ok⟩
private def route19328Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x5d1809022e1809036218090364180902d818090211e8090380e809000f6809 else 0x303980901259809024998090321980902c1980902269809002f1809010f1809) else (if k<3 then 0x10d58090246580902625809009c580900479809002b9809004b980902239809 else 0x4ab809010d38090246380902943809000dd8090046d809000f580900475809)) else (if k<6 then (if k<5 then 0x25c08a0034c08a0304d08a010c708a0206780901147809011878090241b809 else 0x36a0801002a948a004cc08a0244c08a006c408a0254408a0064608a002cc08a) else (if k<7 then 0x14b88010233880103618801016a880101f08801009f0801011f080103630801 else 0x2634801009d480102a94801019a4801029c480100f8480103984801006b8801))) else (if k<12 then (if k<10 then (if k<9 then 0x11d280103912801029c280101d828010398280100b2c8010268c80101934801 else 0x311680102866801018a680101c26801038868010063a801021ca80103432801) else (if k<11 then 0x266180103621801036418010062e80100e0e80100876801001d680102896801 else 0x3a9801012a98010132980103229801012c980102389801012b180101651801)) else (if k<14 then (if k<13 then 0x1079801002b9801004b980102239801002d9801004d98010341980102269801 else 0x1623801004ad8010092d8010222d801002cd801026258010078580100479801) else (if k<15 then 0x30f80100c2780101507801004ab8010032b8010092b8010122b80102893801 else 0x304448a0041c48a0062448a0030c48a002c848a022c048a00488c8a0048f801))))
def route19328 (i : Nat) := (route19328Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit19328 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (19328+x)) (route19328 x)
private theorem certificate19328 : (List.range 128).all audit19328=true := by decide +kernel
private theorem block19328 (j : Nat) (low : 19328≤j) (high : j<19456) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-19328<128 := by omega
  have same : 19328+(j-19328)=j := by omega
  have ok:=List.all_eq_true.mp certificate19328 (j-19328) (List.mem_range.mpr lt)
  exact ⟨route19328 (j-19328), by simpa only [audit19328,same] using ok⟩
private def route19456Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x2304882025c0082034c0082026c00820265108202543082021c2082000cc48a else 0x2c704090347040903870409007b040903930409016d0409026d040903104882) else (if k<3 then 0x1568409007a8409026a84090178840903688409021f0409022f0409024f0409 else 0x15384090193840902638409026584090345840903858409006e8409024e8409)) else (if k<6 then (if k<5 then 0x398440901f04409020f84090227840903078409006b8409022b840900738409 else 0x21e44090316440901d24409019c4409029c440901ac440901b8440901d84409) else (if k<7 then 0x20f4409009744090287440903074409006b440901934409022d440902954409 else 0x6ac4090192c4090194c40900b8c4090198c4090168c40900f0c409008f4409))) else (if k<12 then (if k<10 then (if k<9 then 0x1d124090391240900b624090386240900ba2409029a24090225c4090285c409 else 0x131a409008ea409006aa409001f2409020f240902172409022d240901992409) else (if k<11 then 0x5a640900ca640901c2640903826409011c6409021c6409013864090063a409 else 0x2156409003964090119640903116409001e6409008e640901866409003a6409)) else (if k<14 then (if k<13 then 0x8ae4090302e4090034e40900176409008b6409020b64090033640900c36409 else 0x16c14090015e4090025e4090085e4090205e4090121e4090301e409001ae409) else (if k<15 then 0x3071409006d140902c514090385140901691409034914090166140903621409 else 0x22a940900ca94090152940901c294090342940901c8940902c8940903489409))))
def route19456 (i : Nat) := (route19456Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit19456 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (19456+x)) (route19456 x)
private theorem certificate19456 : (List.range 128).all audit19456=true := by decide +kernel
private theorem block19456 (j : Nat) (low : 19456≤j) (high : j<19584) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-19456<128 := by omega
  have same : 19456+(j-19456)=j := by omega
  have ok:=List.all_eq_true.mp certificate19456 (j-19456) (List.mem_range.mpr lt)
  exact ⟨route19456 (j-19456), by simpa only [audit19456,same] using ok⟩
private def route19584Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x2439409024594090149940902c19409002e9409004e94090146940900aa9409 else 0x69540901e05409004b940900539409012394090223940900c3940901439409) else (if k<3 then 0x4ad4090052d4090122d4090142d40902075409004b54090303540902855409 else 0x228b40900b0b40900d0b4090309340900e2340901623409019834090221d409)) else (if k<6 then (if k<5 then 0x8c740901847409011874090091b4090121b4090281b409004ab4090122b409 else 0x3540c0903a40c090084f40900857409000e7409008a74090112740901827409) else (if k<7 then 0x25c0c09019c0c09031c0c09026c0c0902ac0c09032c0c09034c0c09038c0c09 else 0x9e0c09021e0c09022e0c09028e0c0903260c0902c60c0903460c0903860c09))) else (if k<12 then (if k<10 then (if k<9 then 0x12d0c09014d0c0903190c0903490c0903890c0901d10c0902d10c0903510c09 else 0x2648c0903448c09004f0c09008f0c0903130c0903230c09011d0c09006d0c09) else (if k<11 then 0x4b8c0901498c0903098c0901518c0903418c0903818c09020e8c09030c8c09 else 0x2d4c09010d4c09021c4c09030c4c0900b44c0902944c0900f04c09000f8c09)) else (if k<14 then (if k<13 then 0x2942c0901982c0903182c09000f4c0900874c0902234c0903034c09001d4c09 else 0x2892c0903092c0900d12c0902912c09020e2c0903062c09009a2c09028c2c09) else (if k<15 then 0x472c09008b2c0902132c0903032c09008d2c09010d2c0901252c0901452c09 else 0x2a06c090085ac090121ac090181ac090301ac090094ac090224ac09000f2c09))))
def route19584 (i : Nat) := (route19584Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit19584 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (19584+x)) (route19584 x)
private theorem certificate19584 : (List.range 128).all audit19584=true := by decide +kernel
private theorem block19584 (j : Nat) (low : 19584≤j) (high : j<19712) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-19584<128 := by omega
  have same : 19584+(j-19584)=j := by omega
  have ok:=List.all_eq_true.mp certificate19584 (j-19584) (List.mem_range.mpr lt)
  exact ⟨route19584 (j-19584), by simpa only [audit19584,same] using ok⟩
private def route19712Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x8a6c0901126c0900c26c0902826c0901846c0902846c0903046c0901186c09 else 0x2a41c0903241c0900156c0900856c0900196c0902116c0903016c0901066c09) else (if k<3 then 0x2891c0903091c0903211c09020e1c0903061c0900b21c09028c1c0902641c09 else 0x2489c09000f1c0900471c0900c31c0903031c09010d1c0900651c0901251c09)) else (if k<6 then (if k<5 then 0x269c09004a9c0901229c0900c29c09020c9c0902249c0902289c0901489c09 else 0x615c0902065c0900625c0900e05c09000d9c0900459c0902219c0902419c09) else (if k<7 then 0x770401025e04010045c0820054c082002cc082000d5c0900255c0902115c09 else 0x364840100f884010178840101b8840101e8840103688401022f0401024f0401))) else (if k<12 then (if k<10 then (if k<9 then 0x1538401006d8401006e8401024e8401007a840100ba8401016c840101ac8401 else 0x1d2440103524401019c440101b8440101d8440101f04401006b840100738401) else (if k<11 then 0x198c4010168c40100f0c40101e0c401020f440100d3440101934401023a4401 else 0x1d824010398240100d1c401006ac4010072c40100d2c4010192c4010158c401)) else (if k<14 then (if k<13 then 0x198a401007324010199240101d12401009e240100b62401007a240100ba2401 else 0x63a4010191a401001ea401008ea401009aa401006aa40100aca40100b8a401) else (if k<15 then 0x1c2640103826401011c640101386401015864010170640101e064010113a401 else 0x1316401003a6401005a6401021a640100ca6401013264010312640101a26401))))
def route19712 (i : Nat) := (route19712Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit19712 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (19712+x)) (route19712 x)
private theorem certificate19712 : (List.range 128).all audit19712=true := by decide +kernel
private theorem block19712 (j : Nat) (low : 19712≤j) (high : j<19840) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-19712<128 := by omega
  have same : 19712+(j-19712)=j := by omega
  have ok:=List.all_eq_true.mp certificate19712 (j-19712) (List.mem_range.mpr lt)
  exact ⟨route19712 (j-19712), by simpa only [audit19712,same] using ok⟩
private def route19840Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x52e4010112e4010068e40100176401008b6401011364010039640101196401 else 0x16c1401036414010178140101d81401000ee401001ae401002ae401008ae401) else (if k<3 then 0x158940101c8940102c894010348940101691401034914010166140102aa1401 else 0x146940100aa940100ca940101329401015294010322940101c2940100ac9401)) else (if k<6 then (if k<5 then 0x16854010123940100c39401014394010243940100c994010149940101c19401 else 0x4ad4010052d4010122d4010142d4010340d401009354010069540101925401) else (if k<7 then 0x150b4010190b401009a340100b2340101623401016434010198340101703401 else 0x2ab401004ab4010112b40100a2b4010122b4010118b4010308b4010130b401))) else (if k<12 then (if k<10 then (if k<9 then 0xc8740101487401007074010310740100e0740100c1b4010026b4010046b401 else 0x1d80c010048f4010110f401008a740101127401005874010118740100687401) else (if k<11 then 0xf04c0100b28c0101588c0101688c01006d0c0101c60c0100ba0c0101780c01 else 0x1322c0100e22c0101622c0100d82c0101982c0100b84c0101984c0102a84c01)) else (if k<14 then (if k<13 then 0xc26c0101186c010092ac010122ac010190ac0102912c01009a2c0100b22c01 else 0x3091c01004e1c0100aa1c0101681c01008a6c0101126c0102126c0100a26c01) else (if k<15 then 0x2a40e0a01580e0202a40e02000cc482022154820045848200588482004a9c01 else 0x194c242003166420268c22a0268c2220268c212000ea61201580e0a000ea60a))))
def route19840 (i : Nat) := (route19840Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit19840 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (19840+x)) (route19840 x)
private theorem certificate19840 : (List.range 128).all audit19840=true := by decide +kernel
private theorem block19840 (j : Nat) (low : 19840≤j) (high : j<19968) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-19840<128 := by omega
  have same : 19840+(j-19840)=j := by omega
  have ok:=List.all_eq_true.mp certificate19840 (j-19840) (List.mem_range.mpr lt)
  exact ⟨route19840 (j-19840), by simpa only [audit19840,same] using ok⟩
private def route19968Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x301aa1a01ab020a0301aa0a01ab02020257027a0031667a0268c25a02570242 else 0x1ab026a0301aa6201ab02420301aa4201ab023a01ab02320301aa2a0301aa22) else (if k<3 then 0xb308e2019a20e2030b08ea022a2972033301620333017201ab027a0301aa7a else 0x29128ba002aa94a0112a8ca030b08d200b308d201a1a0d200aa296202a82962)) else (if k<6 then (if k<5 then 0xaa2922022a29220112a8aa00aa292a02a8292a00b308aa0031b932002aa93a else 0x298390a02b8310a00a8a91a02a8291a022a291a0291289a0199811a00a8a922) else (if k<7 then 0x9548ea028168ea015620ea01a580ea030f00ea016a80ea02a940f2016a80f2 else 0x15620e20016a8e201a580e2030f00e2020e0cea00330cea03030cea0181a4ea))) else (if k<12 then (if k<10 then (if k<9 then 0x30f00da0142a8da016a80da020e0ce201a484e200e20ce2019a40e2018a60e2 else 0xd10cda00330cda0181a4da028168da02a940da015620da00b4895a01a580da) else (if k<11 then 0x29428d201a580d20142a8d200f300d200446d5a011264da020e0cda03060cda else 0x446d5200a4a4d200d10cd20181a4d2028468d2028168d20056a0d2015620d2)) else (if k<14 then (if k<13 then 0x2a940ba029428ba016a80ba02c4454a0246454a020f04ca029540ca0016a8ca else 0x15620aa0142a8aa00f300aa004cc532006465320268c0b20055453a0047453a) else (if k<15 then 0x2304d2a000f0caa03060caa00d10caa03030caa00e0e0aa028168aa0113c12a else 0x29448a2028468a2024a48a200e0e0a2015620a2029428a20115452a00036d2a))))
def route19968 (i : Nat) := (route19968Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit19968 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (19968+x)) (route19968 x)
private theorem certificate19968 : (List.range 128).all audit19968=true := by decide +kernel
private theorem block19968 (j : Nat) (low : 19968≤j) (high : j<20096) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-19968<128 := by omega
  have same : 19968+(j-19968)=j := by omega
  have ok:=List.all_eq_true.mp certificate19968 (j-19968) (List.mem_range.mpr lt)
  exact ⟨route19968 (j-19968), by simpa only [audit19968,same] using ok⟩
private def route20096Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0x16a809a0074452200a4a4a201a424a2030704a200d10ca2019824a2000e68a2 else 0x24a489a0070e09a0056a09a0156209a0016a89a0294289a01a5809a030f009a) else (if k<3 then 0x37411200e0e092015680920156209200e3089200446d1a0055451a00a4a49a else 0x2ec10a026598090295680900446d1202464512030cf00100f0f00100330c92)) else (if k<6 then (if k<5 then 0x19a6401030f0c09016a9409019a64090045c50a0078450a001e590a010ed10a else 0x1a8000001980000017000000160000001280000011800f30c01016a9401) else (if k<7 then 0x300000002d8000002c8000002c000000290000002800000027800000238 else 0x4300000042000000410000003f8000003d8000003b00000039000000358))) else (if k<12 then (if k<10 then (if k<9 then 0x5d8000005c8000004d0000004c000000498000004880000047800000440 else 0x738000006f0000006e8000006c8000006b8000006800000061000000600) else (if k<11 then 0x800000007f0000007c8000007b8000007a8000007980000078000000760 else 0x99000000978000009400000093800000918000008c8000008b800000810)) else (if k<14 then (if k<13 then 0xbc000000b5000000b4000000b1800000b08000009c0000009b0000009a0 else 0xca000000c8000000c6800000c2000000c1800000bf800000be800000be0) else (if k<15 then 0xdf800000d2000000d1000000d0000000ce800000cd800000cc800000cb8 else 0xf0800000ee800000ed800000ed000000eb000000e4000000e3000000e08))))
def route20096 (i : Nat) := (route20096Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit20096 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (20096+x)) (route20096 x)
private theorem certificate20096 : (List.range 128).all audit20096=true := by decide +kernel
private theorem block20096 (j : Nat) (low : 20096≤j) (high : j<20224) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-20096<128 := by omega
  have same : 20096+(j-20096)=j := by omega
  have ok:=List.all_eq_true.mp certificate20096 (j-20096) (List.mem_range.mpr lt)
  exact ⟨route20096 (j-20096), by simpa only [audit20096,same] using ok⟩
private def route20224Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0xfd800000fc800000fb800000fa800000f9000000f7000000f5800000f10 else 0x122000001218000011f8000011a800001198000010100000100000000ff0) else (if k<3 then 0x1418000013c8000013b8000012a000001290000012800000127000001258 else 0x17a8000014c0000014b0000014a000001490000014780000144000001438)) else (if k<6 then (if k<5 then 0x19280000192000001900000018f8000018c8000018c000001808000017e0 else 0x1a38000019f0000019c8000019b800001990000019800000194800001938) else (if k<7 then 0x1be800001bd800001bd000001bb000001ba800001b2000001af800001a70 else 0x1d4800001d4000001ce800001c9000001c5800001c3000001c2000001bf8))) else (if k<12 then (if k<10 then (if k<9 then 0x1ef000001ed000001ec800001e5000001e2800001d9000001d6800001d58 else 0x200800001f9000001f6800001f4000001f3000001f1800001f0800001ef8) else (if k<11 then 0x2110000020f8000020e8000020d8000020d0000020b0000020a800002030 else 0x228800002278000022680000226000002208000021700000214800002120)) else (if k<14 then (if k<13 then 0x2610000023d0000023a800002398000023880000238000002328000022b0 else 0x27e8000027d8000027c0000026c000002698000026600000265000002638) else (if k<15 then 0x2a90000029c0000029a80000299800002980000028a00000289000002810 else 0x398297200002c2000002c1000002b8000002b7000002ad000002ab800002aa8))))
def route20224 (i : Nat) := (route20224Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit20224 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (20224+x)) (route20224 x)
private theorem certificate20224 : (List.range 128).all audit20224=true := by decide +kernel
private theorem block20224 (j : Nat) (low : 20224≤j) (high : j<20352) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-20224<128 := by omega
  have same : 20224+(j-20224)=j := by omega
  have ok:=List.all_eq_true.mp certificate20224 (j-20224) (List.mem_range.mpr lt)
  exact ⟨route20224 (j-20224), by simpa only [audit20224,same] using ok⟩
private def route20352Pages (k : Nat) : Nat := (if k<8 then (if k<4 then (if k<2 then (if k<1 then 0xde000000af000000ab000000870000005580000054800c56922004f492a else 0x1e1800001e0000001cc000001ab800001aa8000014600000114800000f78) else (if k<3 then 0x28c8000028380000276000002738000023b8000021d80000215800001ff8 else 0x3e1b392035a3b9202f4f20900002ba000002b3000002900000029e0000029d8)) else (if k<6 then (if k<5 then 0x34b9ba201bf12a2035a3b9a03a5b39a02b53b9a031e3b9a00b5bb9a03527b9a else 0x1bf12ba00c9beba035a3baa034abbaa034b9baa00b5bbaa0232beaa03d932a2) else (if k<7 then 0x3d932ca036b93ca02f0bbca03d932ba03e8b3ba035a3bba02d1bbba00f1bbba else 0x3e1b3da02f13bda00be9ada03c656da02f13bd2036a9bd200b5bbd200c7d6d2))) else (if k<12 then (if k<10 then (if k<9 then 0x32b9b9a031abb9203d932f2015e3bf203d932ea035a3bea017ab3e2035a3be2 else 0x32b9bca01bab3ba03a9b3ba02b1bbba031abbba032b9bba02b1bbaa03a9b3a2) else (if k<11 then 0x31abbf2032b9bf2031abbea032b9bd201bab3ca03a9b3ca02b1bbca031abbca else 0x8580000082803eb228201b72b820197ab8203d4c68201bab3f202b1bbf2)) else (if k<14 then (if k<13 then 0xa18000009f8035abb1203e5b312035e3b12000008d8000008d002adb712 else 0x32f9b1a03e5b31a02f53b1a035e3b1a00f5bb1a035a7b1a00f1fb1a031e7b1a) else (if k<15 then 0x36b972a00000d7803adb322034f9b2200000b6000000b5800000a8800000a48 else 0x2b5bb2a035e3b2a00f5bb2a034ebb2a034f9b2a034afb2a00000e5000000e48))))
def route20352 (i : Nat) := (route20352Pages (i/8) >>> (32*(i%8))) % (2^32)

private def audit20352 (x : Nat) : Bool := sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get (20352+x)) (route20352 x)
private theorem certificate20352 : (List.range 128).all audit20352=true := by decide +kernel
private theorem block20352 (j : Nat) (low : 20352≤j) (high : j<20480) :
    ∃ r, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) r=true := by
  have lt : j-20352<128 := by omega
  have same : 20352+(j-20352)=j := by omega
  have ok:=List.all_eq_true.mp certificate20352 (j-20352) (List.mem_range.mpr lt)
  exact ⟨route20352 (j-20352), by simpa only [audit20352,same] using ok⟩
theorem solution (j : Nat) (low : 18432≤j) (high : j<20480) : ∃ route, sudoku16_xor_84_initial_clause_check 880 59 (Xor84PublicWhole59.get j) route=true := by
  by_cases cut : j<19456
  ·
    by_cases cut : j<18944
    ·
      by_cases cut : j<18688
      ·
        by_cases cut : j<18560
        ·
          exact block18432 j (by omega) (by omega)
        ·
          exact block18560 j (by omega) (by omega)
      ·
        by_cases cut : j<18816
        ·
          exact block18688 j (by omega) (by omega)
        ·
          exact block18816 j (by omega) (by omega)
    ·
      by_cases cut : j<19200
      ·
        by_cases cut : j<19072
        ·
          exact block18944 j (by omega) (by omega)
        ·
          exact block19072 j (by omega) (by omega)
      ·
        by_cases cut : j<19328
        ·
          exact block19200 j (by omega) (by omega)
        ·
          exact block19328 j (by omega) (by omega)
  ·
    by_cases cut : j<19968
    ·
      by_cases cut : j<19712
      ·
        by_cases cut : j<19584
        ·
          exact block19456 j (by omega) (by omega)
        ·
          exact block19584 j (by omega) (by omega)
      ·
        by_cases cut : j<19840
        ·
          exact block19712 j (by omega) (by omega)
        ·
          exact block19840 j (by omega) (by omega)
    ·
      by_cases cut : j<20224
      ·
        by_cases cut : j<20096
        ·
          exact block19968 j (by omega) (by omega)
        ·
          exact block20096 j (by omega) (by omega)
      ·
        by_cases cut : j<20352
        ·
          exact block20224 j (by omega) (by omega)
        ·
          exact block20352 j (by omega) (by omega)
#print axioms solution
